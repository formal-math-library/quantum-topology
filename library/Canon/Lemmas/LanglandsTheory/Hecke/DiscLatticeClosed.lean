import Canon.Lemmas.LanglandsTheory.Hecke.DiscLatticeCoords
import Canon.Lemmas.LanglandsStatement.Hecke.ModificationCoords
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Incidence

/-!
# Closed conditions on lattices in a torsor on a punctured disc

A submodule of coordinates with projective quotient is that of a bounded lattice exactly over a
closed subscheme of the parameters, and one lattice lies in another after a change of parameters
exactly over a closed subscheme.

## Main results

* `LanglandsTheory.Hecke.exists_ideal_boundedCoords`
* `LanglandsTheory.Hecke.exists_ideal_pushLattice_le`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open HopfAlgebra RightComodule ClassicalLanglands BeilinsonDrinfeldGrassmannian
open Grassmannian (extendSubmodule vectorMap)
open scoped TensorProduct

namespace LanglandsTheory.Hecke

attribute [local instance] rowsParamModule rowsParamModule_tower

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {A : Type u} [CommRing A] [Algebra k A]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {T : AffineTorsor k H (discRing x)} {n : ℕ} {c : Fin n → Fin n → H} {ι : Type u} [Fintype ι]
  {w : ι → T.rows c} {m : ℕ}
  (hc : FDComod.IsComatrix (k := k) c)
  (hw : ∀ v, ∃ r, v - Fintype.linearCombination R w r ∈
    discKer x 0 ^ (2 * m) • (⊤ : Submodule (discRing x) (T.rows c)))

include hc hw

/-- **Coordinates of lattices on the disc form a closed condition.** -/
theorem exists_ideal_isLatticeCoords_diskFrame (f : R →ₐ[k] A) (N : Submodule A (ι → A))
    [Module.Projective A ((ι → A) ⧸ N)] :
    ∃ 𝔞 : Ideal A, ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
      (f' : R →ₐ[k] B), (IsScalarTower.toAlgHom k A B).comp f = f' →
      ((∃ L : Submodule (discRing (paramTuple x f')) ((diskTorsor T f').rows c),
          discKer (paramTuple x f') 0 ^ (2 * m) • ⊤ ≤ L ∧
            latticeCoords B (diskFrame w f') L = extendSubmodule B N) ↔
        𝔞 ≤ RingHom.ker (algebraMap A B)) := by
  obtain ⟨𝔞, h⟩ := exists_ideal_isLatticeCoords (exists_sub_diskFrame_mem hc hw f) N
  refine ⟨𝔞, fun B _ _ _ _ f' hg => ?_⟩
  let _ : Algebra A (discRing (paramTuple x f')) :=
    ((algebraMap B (discRing (paramTuple x f'))).comp (algebraMap A B)).toAlgebra
  let _ : Module A ((diskTorsor T f').rows c) := Module.compHom _ (algebraMap A B)
  have : IsScalarTower A B ((diskTorsor T f').rows c) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨φ, φE, -, hφE, hQC⟩ := exists_isQuotientChange_of_hom (y := paramTuple x f)
    (z := paramTuple x f') (paramTuple_comp hg) hc (diskChange T hg) (2 * m)
  have hframe : φE ∘ diskFrame w f = diskFrame w f' :=
    funext fun i => (hφE _).trans (mapRows_diskFrame w hg i)
  have h' := h B _ _ _ φ φE hQC
  rwa [hframe] at h'

/-- **Bounded modifications on the disc with given coordinates form a closed condition.** -/
theorem exists_ideal_isModificationCoords_diskFrame
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => c p.1 p.2) = ⊤)
    {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) (f : R →ₐ[k] A)
    {L : Submodule (discRing (paramTuple x f)) ((diskTorsor T f).rows c)}
    (hL : discKer (paramTuple x f) 0 ^ (2 * m) • ⊤ ≤ L)
    [Module.Projective A ((ι → A) ⧸ latticeCoords A (diskFrame w f) L)] :
    ∃ 𝔞 : Ideal A, ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
      (f' : R →ₐ[k] B), (IsScalarTower.toAlgHom k A B).comp f = f' →
      (IsModificationCoords B (discKer (paramTuple x f') 0) (diskRestrict T f') (diskFrame w f') m
          (extendSubmodule B (latticeCoords A (diskFrame w f) L)) ↔
        𝔞 ≤ RingHom.ker (algebraMap A B)) := by
  obtain ⟨𝔞, h⟩ := exists_ideal_isModificationCoords (f := diskRestrict T f)
    (isBandIdeal_discKer (paramTuple x f)) hc htop hμ (exists_sub_diskFrame_mem hc hw f) hL
  refine ⟨𝔞, fun B _ _ _ _ f' hg => ?_⟩
  let _ : Algebra A (discRing (paramTuple x f')) :=
    ((algebraMap B (discRing (paramTuple x f'))).comp (algebraMap A B)).toAlgebra
  let _ : Algebra (discRing (paramTuple x f)) (discRing (paramTuple x f')) :=
    (discHom (paramTuple_comp hg)).toRingHom.toAlgebra
  let _ : Module A ((diskTorsor T f').rows c) := Module.compHom _ (algebraMap A B)
  have : IsScalarTower A B ((diskTorsor T f').rows c) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨φ, φE, hφ, hφE, hQC⟩ := exists_isQuotientChange_of_hom (y := paramTuple x f)
    (z := paramTuple x f') (paramTuple_comp hg) hc (diskChange T hg) (2 * m)
  have hframe : φE ∘ diskFrame w f = diskFrame w f' :=
    funext fun i => (hφE _).trans (mapRows_diskFrame w hg i)
  have hθ : ∀ e : ℕ, ∃ θ : B ⊗[A] (discRing (paramTuple x f) ⧸ discKer (paramTuple x f) 0 ^ e) →+
      discRing (paramTuple x f') ⧸ discKer (paramTuple x f') 0 ^ e, Function.Injective θ ∧
        ∀ s, θ (1 ⊗ₜ Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (algebraMap _ _ s) := fun e => by
    have hθ' := exists_quotient_change_discHom (paramTuple_comp (x := x) hg) e
    rw [show (IsScalarTower.toAlgHom k A B).toRingHom.toAlgebra = ‹Algebra A B› from
      Algebra.algebra_ext _ _ fun _ => rfl] at hθ'
    obtain ⟨θ, hθb, hθe⟩ := hθ'
    refine ⟨θ, hθb.1, fun s => (hθe 1 s).trans (congrArg _ ?_)⟩
    rw [map_one, one_mul]
    rfl
  have h' := h B _ (puncturedRing (paramTuple x f')) (diskTorsor T f') (diskPunctured T f')
    (discKer (paramTuple x f') 0) φ (discHom (paramTuple_comp hg))
    (puncturedHom (paramTuple_comp hg)) (diskRestrict T f') (diskChange T hg)
    (diskPuncturedChange T hg) φE (isBandIdeal_discKer _) (map_discKer_discHom _) hφ (fun _ => rfl)
    (fun s => puncturedHom_algebraMap _ s) (diskPuncturedChange_comm T hg) hφE hQC hθ
  rwa [hframe] at h'

/-- **The coordinates of bounded lattices form a closed condition on the parameters.** -/
theorem exists_ideal_boundedCoords
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => c p.1 p.2) = ⊤)
    {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) (f : R →ₐ[k] A) (N : Submodule A (ι → A))
    [Module.Projective A ((ι → A) ⧸ N)] :
    ∃ 𝔞 : Ideal A, ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
      (f' : R →ₐ[k] B), (IsScalarTower.toAlgHom k A B).comp f = f' →
      ((∃ Λ : Submodule (discRing (paramTuple x f')) (DiskRows n T f'),
          IsBoundedBy c m Λ ∧ boundedCoords w m Λ = extendSubmodule B N) ↔
        𝔞 ≤ RingHom.ker (algebraMap A B)) := by
  classical
  obtain ⟨𝔞₁, h₁⟩ := exists_ideal_isLatticeCoords_diskFrame hc hw f N
  -- over the closed part where the coordinates are those of a lattice
  let f₁ : R →ₐ[k] A ⧸ 𝔞₁ := (IsScalarTower.toAlgHom k A (A ⧸ 𝔞₁)).comp f
  obtain ⟨L₁, hL₁, hN₁⟩ := (h₁ (A ⧸ 𝔞₁) f₁ rfl).2 (by
    rw [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker])
  have : Module.Projective (A ⧸ 𝔞₁)
      ((ι → A ⧸ 𝔞₁) ⧸ latticeCoords (A ⧸ 𝔞₁) (diskFrame w f₁) L₁) := by
    rw [hN₁]
    exact Grassmannian.projective_quotient_extendSubmodule N _
  obtain ⟨𝔞₂, h₂⟩ := exists_ideal_isModificationCoords_diskFrame hc hw htop hμ f₁ hL₁
  refine ⟨𝔞₂.comap (Ideal.Quotient.mk 𝔞₁), fun B _ _ _ _ f' hg => ?_⟩
  have hle : 𝔞₁ ≤ 𝔞₂.comap (Ideal.Quotient.mk 𝔞₁) := fun a ha => by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 ha]
    exact zero_mem _
  -- the test where the first condition holds
  have key : 𝔞₁ ≤ RingHom.ker (algebraMap A B) →
      (IsModificationCoords B (discKer (paramTuple x f') 0) (diskRestrict T f')
          (diskFrame w f') m (extendSubmodule B N) ↔
        𝔞₂.comap (Ideal.Quotient.mk 𝔞₁) ≤ RingHom.ker (algebraMap A B)) := fun h => by
    let _ : Algebra (A ⧸ 𝔞₁) B := (Ideal.Quotient.lift 𝔞₁ (algebraMap A B) h).toAlgebra
    have : IsScalarTower A (A ⧸ 𝔞₁) B := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsScalarTower k (A ⧸ 𝔞₁) B := IsScalarTower.of_algebraMap_eq fun r => by
      rw [IsScalarTower.algebraMap_apply k A (A ⧸ 𝔞₁), ← IsScalarTower.algebraMap_apply A (A ⧸ 𝔞₁),
        ← IsScalarTower.algebraMap_apply]
    have hg₁ : (IsScalarTower.toAlgHom k (A ⧸ 𝔞₁) B).comp f₁ = f' := by
      rw [← hg]
      exact AlgHom.ext fun _ => rfl
    rw [← Grassmannian.extendSubmodule_extendSubmodule (B := A ⧸ 𝔞₁) B N, ← hN₁, h₂ B f' hg₁]
    constructor
    · exact fun h' a ha => h' ha
    · intro h' b hb
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact h' hb
  constructor
  · rintro ⟨Λ, hb, hN⟩
    exact (key ((h₁ B f' hg).1 ⟨_, hb.smul_top_le, hN⟩)).1 (hN ▸ hb.isModificationCoords)
  · intro h
    obtain ⟨Q, φ, h1, h2, hN⟩ := (key (hle.trans h)).2 h
    exact ⟨φ.rowsImage c, ⟨⟨Q, φ, rfl⟩, h1, h2⟩, hN.symm⟩

/-- **One lattice lies in another over a closed subscheme**, for a bounded lattice and a submodule
of the lattice of the torsor. -/
theorem exists_ideal_pushLattice_le {f : R →ₐ[k] A}
    {Λ : Submodule (discRing (paramTuple x f)) (DiskRows n T f)} (hb : IsBoundedBy c m Λ)
    [Module.Projective A ((ι → A) ⧸ boundedCoords w m Λ)]
    {P : Submodule (discRing (paramTuple x f)) (DiskRows n T f)} (hP : P ≤ baseLattice T c f) :
    ∃ 𝔞 : Ideal A, ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
      (f' : R →ₐ[k] B) (hg : (IsScalarTower.toAlgHom k A B).comp f = f'),
      (pushLattice T hg P ≤ pushLattice T hg (discKer (paramTuple x f) 0 ^ m • Λ) ↔
        𝔞 ≤ RingHom.ker (algebraMap A B)) := by
  classical
  choose r hr using exists_sub_diskFrame_mem hc hw f
  obtain ⟨𝔞, h⟩ := Grassmannian.exists_ideal_mem_extendSubmodule.{u, u} (boundedCoords w m Λ)
    (r '' (P.comap (diskRowsMap c T f) : Set _))
  refine ⟨𝔞, fun B _ _ _ _ f' hg => ?_⟩
  obtain ⟨hb', hN⟩ := hb.push hc hg hw
  let L' := (discKer (paramTuple x f') 0 ^ m • pushLattice T hg Λ).comap (diskRowsMap c T f')
  have hL' : pushLattice T hg (discKer (paramTuple x f) 0 ^ m • Λ) =
      discKer (paramTuple x f') 0 ^ m • pushLattice T hg Λ := by
    rw [pushLattice_smul, Ideal.map_pow]
    exact congrArg (· ^ m • pushLattice T hg Λ) (map_discKer_discHom _)
  let _ : Algebra A (discRing (paramTuple x f')) :=
    ((algebraMap B (discRing (paramTuple x f'))).comp (algebraMap A B)).toAlgebra
  let _ : Module A ((diskTorsor T f').rows c) := Module.compHom _ (algebraMap A B)
  have : IsScalarTower A B ((diskTorsor T f').rows c) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨φ, φE, -, hφE, hQC⟩ := exists_isQuotientChange_of_hom (y := paramTuple x f)
    (z := paramTuple x f') (paramTuple_comp hg) hc (diskChange T hg) (2 * m)
  have hframe : φE ∘ diskFrame w f = diskFrame w f' :=
    funext fun i => (hφE _).trans (mapRows_diskFrame w hg i)
  have hmap : ∀ v, diskRowsMap c T f' (φE v) =
      (diskPuncturedChange T hg).toAlgHom ∘ diskRowsMap c T f v := fun v => funext fun i => by
    rw [hφE]
    exact diskPuncturedChange_comm T hg ((v : Fin n → (diskTorsor T f).A) i)
  -- a vector goes into the lattice when its coordinates do
  have hvec : ∀ v, (φE v ∈ L' ↔ vectorMap B (r v) ∈ extendSubmodule B (boundedCoords w m Λ)) :=
    fun v => by
      have hdiff : φE v - Fintype.linearCombination B (φE ∘ diskFrame w f) (vectorMap B (r v)) ∈
          discKer (paramTuple x f') 0 ^ (2 * m) •
            (⊤ : Submodule (discRing (paramTuple x f')) ((diskTorsor T f').rows c)) := by
        rw [linearCombination_vectorMap, ← map_sub]
        exact hQC.map_mem (hr v)
      rw [hframe] at hdiff
      refine (L'.sub_mem_iff_left (hb'.smul_top_le hdiff)).symm.trans ?_ |>.trans
        (SetLike.ext_iff.1 hN (vectorMap B (r v)))
      rw [sub_sub_cancel]
      rfl
  rw [← h B, hL']
  constructor
  · rintro hle _ ⟨v, hv, rfl⟩
    refine (hvec v).1 ?_
    refine Submodule.mem_comap.2 ?_
    rw [hmap]
    exact hle (mem_pushLattice hg hv)
  · intro hall
    refine Submodule.span_le.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hP hp
    have h' : φE ⟨u, hu⟩ ∈ L' := (hvec ⟨u, hu⟩).2 (hall _ ⟨⟨u, hu⟩, hp, rfl⟩)
    exact cast (congrArg (· ∈ discKer (paramTuple x f') 0 ^ m • pushLattice T hg Λ) (hmap ⟨u, hu⟩)) h'

end LanglandsTheory.Hecke
