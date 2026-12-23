import Canon.Lemmas.LanglandsTheory.Hecke.DiscLattices
import Canon.Lemmas.LanglandsStatement.Hecke.ModificationBound
import Canon.Lemmas.LanglandsStatement.Hecke.BandIdealLocal
import Canon.Lemmas.LanglandsStatement.Hecke.QuotientChange

/-!
# Coordinates of bounded lattices in a torsor on a punctured disc

Sections of the bundle of rows of a torsor on a disc that span it modulo a power of the ideal of
the graphs do so over every algebra under the parameters.  A lattice that this power moves into
the lattice of the torsor, and back, has coordinates in them, which extend along maps of algebras
and determine it.

## Main definitions

* `LanglandsTheory.Hecke.diskFrame`, `LanglandsTheory.Hecke.boundedCoords`: the images of the
  sections and the coordinates.
* `LanglandsTheory.Hecke.IsBoundedBy`: bounded lattices.

## Main results

* `LanglandsTheory.Hecke.exists_isQuotientChange_of_hom`
* `LanglandsTheory.Hecke.IsBoundedBy.push`, `LanglandsTheory.Hecke.IsBoundedBy.eq_of_coords`
* `LanglandsTheory.Hecke.exists_isBoundedBy`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open HopfAlgebra ClassicalLanglands BeilinsonDrinfeldGrassmannian
open Grassmannian (extendSubmodule)
open scoped TensorProduct

namespace LanglandsTheory.Hecke

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A : Type u} [CommRing A] [Algebra k A] {B : Type u} [CommRing B] [Algebra k B]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {y : I → ((Spec (.of A)).asOver (Spec (.of k)) ⟶ X)}
  {z : I → ((Spec (.of B)).asOver (Spec (.of k)) ⟶ X)}
  {n : ℕ} {c : Fin n → Fin n → H}

/-- The rows of a torsor on a disc as a module over the parameters. -/
@[reducible] def rowsParamModule (T : AffineTorsor k H (discRing y)) : Module A (T.rows c) :=
  Module.compHom _ (algebraMap A (discRing y))

attribute [local instance] rowsParamModule

theorem rowsParamModule_tower (T : AffineTorsor k H (discRing y)) :
    IsScalarTower A (discRing y) (T.rows c) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

attribute [local instance] rowsParamModule_tower

/-- **A map of torsors over a map of discs changes rows by extension of scalars** modulo the
powers of the ideal of the graphs. -/
theorem exists_isQuotientChange_of_hom [Algebra A B] [IsScalarTower k A B]
    (hz : ∀ j, z j = algHomEquivSpec (IsScalarTower.toAlgHom k A B) ≫ y j)
    (hc : FDComod.IsComatrix (k := k) c) {T : AffineTorsor k H (discRing y)}
    {T' : AffineTorsor k H (discRing z)} (G : AffineTorsor.Hom (discHom hz) T T') (e : ℕ) :
    letI : Algebra A (discRing z) :=
      ((algebraMap B (discRing z)).comp (algebraMap A B)).toAlgebra
    letI : Algebra (discRing y) (discRing z) := (discHom hz).toRingHom.toAlgebra
    letI : Module A (T'.rows c) := Module.compHom _ (algebraMap A B)
    haveI : IsScalarTower A B (T'.rows c) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    ∃ (φ : discRing y →ₐ[A] discRing z) (φE : T.rows c →ₗ[A] T'.rows c),
      (∀ s, φ s = discHom hz s) ∧ (∀ v, φE v = G.mapRows v) ∧
      IsQuotientChange (B := B) (discKer y 0 ^ e) (discKer z 0 ^ e) φ φE := by
  let _ : Algebra A (discRing z) := ((algebraMap B (discRing z)).comp (algebraMap A B)).toAlgebra
  let _ : Algebra (discRing y) (discRing z) := (discHom hz).toRingHom.toAlgebra
  let _ : Module A (T'.rows c) := Module.compHom _ (algebraMap A B)
  have : IsScalarTower A B (T'.rows c) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower A (discRing y) (discRing z) :=
    IsScalarTower.of_algebraMap_eq fun a => (discHom_algebraMap hz a).symm
  let _ : Algebra (discRing y) T'.A :=
    ((algebraMap (discRing z) T'.A).comp (algebraMap (discRing y) (discRing z))).toAlgebra
  have : IsScalarTower (discRing y) (discRing z) T'.A :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A (discRing y) (T'.rows c) :=
    IsScalarTower.of_algebraMap_smul fun a v => by
      rw [← algebraMap_smul (discRing z) (algebraMap A (discRing y) a) v,
        ← IsScalarTower.algebraMap_apply A (discRing y) (discRing z)]
      rfl
  have := T.isTorsor.projective_equivariantRows hc
  have := T.isTorsor.finite_equivariantRows hc
  have : Module.Projective (discRing y) (T.rows c) := ‹_›
  have : Module.Finite (discRing y) (T.rows c) := ‹_›
  let φE : T.rows c →ₗ[discRing y] T'.rows c :=
    { toFun := G.mapRows
      map_add' := map_add G.mapRows
      map_smul' := fun b v => (G.mapRows_smul b v).trans (algebraMap_smul (discRing z) b _) }
  have hθ' := exists_quotient_change_discHom hz e
  rw [show (IsScalarTower.toAlgHom k A B).toRingHom.toAlgebra = ‹Algebra A B› from
    Algebra.algebra_ext _ _ fun _ => rfl] at hθ'
  obtain ⟨θ, hθ, hθe⟩ := hθ'
  have hbc := G.bijective_liftBaseChange_rows (fun _ => rfl) hc φE fun _ => rfl
  have hJ : (discKer y 0 ^ e).map (algebraMap (discRing y) (discRing z)) = discKer z 0 ^ e := by
    rw [Ideal.map_pow]
    exact congrArg (· ^ e) (map_discKer_discHom _)
  exact ⟨IsScalarTower.toAlgHom A (discRing y) (discRing z), φE.restrictScalars A, fun _ => rfl,
    fun _ => rfl, IsQuotientChange.of_bijective φE hbc hJ θ hθ hθe⟩

variable {T : AffineTorsor k H (discRing x)} {ι : Type u}

/-- The images of sections over the parameters. -/
def diskFrame (z : ι → T.rows c) (f : R →ₐ[k] A) : ι → (diskTorsor T f).rows c :=
  fun i => (toDiskTorsor T f).mapRows (z i)

variable {f : R →ₐ[k] A} {g : A →ₐ[k] B} {f' : R →ₐ[k] B}

/-- The images of sections are compatible. -/
theorem mapRows_diskFrame (z : ι → T.rows c) (hg : g.comp f = f') (i : ι) :
    (diskChange T hg).mapRows (diskFrame z f i) = diskFrame z f' i :=
  Subtype.ext (funext fun j => diskChange_apply T hg ((z i : Fin n → T.A) j))

variable [Fintype ι] {w : ι → T.rows c}

/-- **Sections spanning modulo a power over the parameters do so over every algebra under them.** -/
theorem exists_sub_diskFrame_mem (hc : FDComod.IsComatrix (k := k) c) {e : ℕ}
    (hw : ∀ v, ∃ r, v - Fintype.linearCombination R w r ∈
      discKer x 0 ^ e • (⊤ : Submodule (discRing x) (T.rows c)))
    (f : R →ₐ[k] A) (v : (diskTorsor T f).rows c) :
    ∃ r, v - Fintype.linearCombination A (diskFrame w f) r ∈ discKer (paramTuple x f) 0 ^ e •
        (⊤ : Submodule (discRing (paramTuple x f)) ((diskTorsor T f).rows c)) := by
  let _ := f.toRingHom.toAlgebra
  have : IsScalarTower k R A := .of_algebraMap_eq fun a => (f.commutes a).symm
  let _ : Algebra R (discRing (paramTuple x f)) :=
    ((algebraMap A (discRing (paramTuple x f))).comp (algebraMap R A)).toAlgebra
  let _ : Module R ((diskTorsor T f).rows c) := Module.compHom _ (algebraMap R A)
  have : IsScalarTower R A ((diskTorsor T f).rows c) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨φ, φE, -, hφE, hQC⟩ := exists_isQuotientChange_of_hom (y := x) (z := paramTuple x f)
    (fun _ => rfl) hc (toDiskTorsor T f) e
  have hframe : φE ∘ w = diskFrame w f := funext fun i => hφE (w i)
  exact hframe ▸ hQC.exists_sub_mem hw v

variable (T c) in
/-- The rows of the torsor on the disc as rows on the punctured disc. -/
abbrev diskRowsMap (f : R →ₐ[k] A) :
    (diskTorsor T f).rows c →ₗ[discRing (paramTuple x f)] DiskRows n T f :=
  ((diskRestrict T f).toBaseAlgHom.toLinearMap.compLeft (Fin n)).comp
    ((diskTorsor T f).rows c).subtype

variable (c) in
/-- A lattice bounded by `m`. -/
def IsBoundedBy (m : ℕ) {f : R →ₐ[k] A}
    (Λ : Submodule (discRing (paramTuple x f)) (DiskRows n T f)) : Prop :=
  IsDiskLattice T c Λ ∧ discKer (paramTuple x f) 0 ^ m • Λ ≤ baseLattice T c f ∧
    discKer (paramTuple x f) 0 ^ m • baseLattice T c f ≤ Λ

/-- The coordinates of a lattice bounded by `m`. -/
def boundedCoords (w : ι → T.rows c) (m : ℕ) (Λ : Submodule (discRing (paramTuple x f)) (DiskRows n T f)) :
    Submodule A (ι → A) :=
  latticeCoords A (diskFrame w f)
    ((discKer (paramTuple x f) 0 ^ m • Λ).comap (diskRowsMap c T f))

variable {m : ℕ} {Λ Λ' : Submodule (discRing (paramTuple x f)) (DiskRows n T f)}

/-- Coordinates of a bounded lattice are those of a modification. -/
theorem IsBoundedBy.isModificationCoords (h : IsBoundedBy c m Λ) :
    IsModificationCoords A (discKer (paramTuple x f) 0) (diskRestrict T f) (diskFrame w f) m
      (boundedCoords w m Λ) := by
  obtain ⟨⟨Q, φ, rfl⟩, h₁, h₂⟩ := h
  exact ⟨Q, φ, h₁, h₂, rfl⟩

/-- The multiples of a bounded lattice contain those of the torsor's. -/
theorem IsBoundedBy.smul_top_le (h : IsBoundedBy c m Λ) :
    discKer (paramTuple x f) 0 ^ (2 * m) •
        (⊤ : Submodule (discRing (paramTuple x f)) ((diskTorsor T f).rows c)) ≤
      (discKer (paramTuple x f) 0 ^ m • Λ).comap (diskRowsMap c T f) :=
  smul_top_le_comap h.2.2

/-- The multiples of a bounded lattice are images of rows on the disc. -/
theorem IsBoundedBy.smul_eq_map (h : IsBoundedBy c m Λ) :
    discKer (paramTuple x f) 0 ^ m • Λ =
      ((discKer (paramTuple x f) 0 ^ m • Λ).comap (diskRowsMap c T f)).map (diskRowsMap c T f) :=
  (Submodule.map_comap_eq_of_le fun v hv => by
    obtain ⟨u, hu, rfl⟩ := h.2.1 hv
    exact ⟨⟨u, hu⟩, rfl⟩).symm

/-- A bound may be increased. -/
theorem IsBoundedBy.mono {m' : ℕ} (hm : m ≤ m') (h : IsBoundedBy c m Λ) : IsBoundedBy c m' Λ :=
  ⟨h.1, (Submodule.smul_mono (Ideal.pow_le_pow_right hm) le_rfl).trans h.2.1,
    (Submodule.smul_mono (Ideal.pow_le_pow_right hm) le_rfl).trans h.2.2⟩

variable (hc : FDComod.IsComatrix (k := k) c)

include hc in
/-- **Bounded lattices with the same coordinates are equal.** -/
theorem IsBoundedBy.eq_of_coords
    (hw : ∀ v, ∃ r, v - Fintype.linearCombination R w r ∈
      discKer x 0 ^ (2 * m) • (⊤ : Submodule (discRing x) (T.rows c)))
    (h : IsBoundedBy c m Λ) (h' : IsBoundedBy c m Λ')
    (e : boundedCoords w m Λ = boundedCoords w m Λ') : Λ = Λ' := by
  have hz := exists_sub_diskFrame_mem hc hw f
  have hL : (discKer (paramTuple x f) 0 ^ m • Λ).comap (diskRowsMap c T f) =
      (discKer (paramTuple x f) 0 ^ m • Λ').comap (diskRowsMap c T f) :=
    le_antisymm (le_of_latticeCoords_le hz h.smul_top_le h'.smul_top_le e.le)
      (le_of_latticeCoords_le hz h'.smul_top_le h.smul_top_le e.ge)
  have hs : discKer (paramTuple x f) 0 ^ m • Λ = discKer (paramTuple x f) 0 ^ m • Λ' :=
    h.smul_eq_map.trans ((congrArg (Submodule.map _) hL).trans h'.smul_eq_map.symm)
  exact le_antisymm ((isBandIdeal_discKer (paramTuple x f)).le_of_smul_le_smul hs.le)
    ((isBandIdeal_discKer (paramTuple x f)).le_of_smul_le_smul hs.ge)

include hc in
/-- **Coordinates of bounded lattices extend along maps of algebras.** -/
theorem IsBoundedBy.push [Algebra A B] [IsScalarTower k A B]
    (hg : (IsScalarTower.toAlgHom k A B).comp f = f')
    (hw : ∀ v, ∃ r, v - Fintype.linearCombination R w r ∈
      discKer x 0 ^ (2 * m) • (⊤ : Submodule (discRing x) (T.rows c)))
    (h : IsBoundedBy c m Λ) :
    IsBoundedBy c m (pushLattice T hg Λ) ∧
      boundedCoords w m (pushLattice T hg Λ) = extendSubmodule B (boundedCoords w m Λ) := by
  obtain ⟨hl, h₁, h₂⟩ := h
  obtain ⟨Q, φ, rfl⟩ := hl
  let G₀ := Q.baseChangeHom (discHom (paramTuple_comp (x := x) hg))
  obtain ⟨φ', hφ', -⟩ := G₀.existsUnique_extend
    (χ := IsScalarTower.toAlgHom k (discRing (paramTuple x f')) (puncturedRing (paramTuple x f')))
    (χ' := discToNewPunctured hg) (fun _ => rfl)
    ((diskPuncturedChange T hg).comp φ (χ := discToNewPunctured hg)
      fun b => (puncturedHom_algebraMap (paramTuple_comp hg) b).symm)
  have hφ'e := fun a => DFunLike.congr_fun hφ' a
  let _ : Algebra A (discRing (paramTuple x f')) :=
    ((algebraMap B (discRing (paramTuple x f'))).comp (algebraMap A B)).toAlgebra
  let _ : Algebra (discRing (paramTuple x f)) (discRing (paramTuple x f')) :=
    (discHom (paramTuple_comp hg)).toRingHom.toAlgebra
  let _ : Module A ((diskTorsor T f').rows c) := Module.compHom _ (algebraMap A B)
  have : IsScalarTower A B ((diskTorsor T f').rows c) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨φr, φE, -, hφE, hQC⟩ := exists_isQuotientChange_of_hom (y := paramTuple x f)
    (z := paramTuple x f') (paramTuple_comp hg) hc (diskChange T hg) (2 * m)
  have hframe : φE ∘ diskFrame w f = diskFrame w f' :=
    funext fun i => (hφE _).trans (mapRows_diskFrame w hg i)
  have key := latticeCoords_modification_change (z := diskFrame w f) hc
    (isBandIdeal_discKer (paramTuple x f')).injective (diskChange T hg) (diskPuncturedChange T hg)
    φ φ' G₀ (map_discKer_discHom _) (fun _ => rfl)
    (fun s => puncturedHom_algebraMap (paramTuple_comp hg) s) (diskPuncturedChange_comm T hg) hφ'e
    hφE hQC (exists_sub_diskFrame_mem hc hw f) h₁ h₂
  rw [hframe] at key
  have e : φ'.rowsImage c = pushLattice T hg (φ.rowsImage c) :=
    rowsImage_eq_span hc (fun _ => rfl) φ φ' G₀ (diskPuncturedChange T hg) hφ'e
  rw [← e]
  exact ⟨⟨⟨_, φ', rfl⟩, key.1, key.2.1⟩, key.2.2⟩

include hc in
/-- **Every lattice is bounded.** -/
theorem exists_isBoundedBy (h : IsDiskLattice T c Λ) : ∃ m, IsBoundedBy c m Λ := by
  obtain ⟨Q, φ, rfl⟩ := h
  obtain ⟨m₁, h₁⟩ := (isBandIdeal_discKer (paramTuple x f)).exists_pow_smul_rowsImage_le hc
    (diskRestrict T f) φ
  obtain ⟨m₂, h₂⟩ := (isBandIdeal_discKer (paramTuple x f)).exists_pow_smul_rowsImage_le hc φ
    (diskRestrict T f)
  refine ⟨max m₁ m₂, ⟨Q, φ, rfl⟩, ?_, ?_⟩
  · exact (Submodule.smul_mono (Ideal.pow_le_pow_right (le_max_left _ _)) le_rfl).trans h₁
  · exact (Submodule.smul_mono (Ideal.pow_le_pow_right (le_max_right _ _)) le_rfl).trans h₂

end LanglandsTheory.Hecke
