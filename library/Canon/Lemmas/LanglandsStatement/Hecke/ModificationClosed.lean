import Canon.Lemmas.LanglandsStatement.Hecke.ModificationDetermined
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Incidence

/-!
# Coordinates of modifications form a closed condition

Over an algebra under the parameters, a submodule of coordinates with projective quotient is, after
a change of parameters, that of a bounded modification exactly over a closed subscheme.

## Main result

* `LanglandsStatement.Modification.exists_ideal_isCoords`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra RightComodule BeilinsonDrinfeldGrassmannian
open ClassicalLanglands
open Grassmannian (extendSubmodule)
open scoped TensorProduct

namespace ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {A : Type u} [CommRing A] [Algebra k A]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {n : ℕ} {c : Fin n → Fin n → H} {ι : Type u} [Fintype ι]
  {z : ι → (discTorsor x P (AlgHom.id k R)).rows c} {m : ℕ}

/-- **Coordinates of lattices in the disc form a closed condition.** -/
theorem exists_ideal_isLatticeCoords_discFrame (hc : FDComod.IsComatrix (k := k) c)
    (hz : ∀ v, ∃ r, v - Fintype.linearCombination R z r ∈
      discKer (paramTuple x (AlgHom.id k R)) 0 ^ (2 * m) •
        (⊤ : Submodule (discRing (paramTuple x (AlgHom.id k R)))
          ((discTorsor x P (AlgHom.id k R)).rows c)))
    (f : R →ₐ[k] A) (N : Submodule A (ι → A)) [Module.Projective A ((ι → A) ⧸ N)] :
    ∃ 𝔞 : Ideal A, ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
      (f' : R →ₐ[k] B), (IsScalarTower.toAlgHom k A B).comp f = f' →
      ((∃ L : Submodule (discRing (paramTuple x f')) ((discTorsor x P f').rows c),
          discKer (paramTuple x f') 0 ^ (2 * m) • ⊤ ≤ L ∧
            latticeCoords B (discFrame z f') L = extendSubmodule B N) ↔
        𝔞 ≤ RingHom.ker (algebraMap A B)) := by
  obtain ⟨𝔞, h⟩ := exists_ideal_isLatticeCoords (exists_sub_discFrame_mem hc hz f) N
  refine ⟨𝔞, fun B _ _ _ _ f' hg => ?_⟩
  let _ : Algebra A (discRing (paramTuple x f')) :=
    ((algebraMap B (discRing (paramTuple x f'))).comp (algebraMap A B)).toAlgebra
  let _ : Module A ((discTorsor x P f').rows c) := Module.compHom _ (algebraMap A B)
  have : IsScalarTower A B ((discTorsor x P f').rows c) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨φ, φE, -, hφE, hQC⟩ := exists_isQuotientChange_discChange (x := x) (P := P)
    (c := c) hc hg (2 * m)
  have hframe : φE ∘ discFrame z f = discFrame z f' := funext fun i =>
    (hφE _).trans (mapRows_discFrame z hg i)
  have h' := h B _ _ _ φ φE hQC
  rwa [hframe] at h'

/-- **Bounded modifications in the disc with given coordinates form a closed condition.** -/
theorem exists_ideal_isModificationCoords_discFrame (hc : FDComod.IsComatrix (k := k) c)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => c p.1 p.2) = ⊤)
    {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    (hz : ∀ v, ∃ r, v - Fintype.linearCombination R z r ∈
      discKer (paramTuple x (AlgHom.id k R)) 0 ^ (2 * m) •
        (⊤ : Submodule (discRing (paramTuple x (AlgHom.id k R)))
          ((discTorsor x P (AlgHom.id k R)).rows c)))
    (f : R →ₐ[k] A) {L : Submodule (discRing (paramTuple x f)) ((discTorsor x P f).rows c)}
    (hL : discKer (paramTuple x f) 0 ^ (2 * m) • ⊤ ≤ L)
    [Module.Projective A ((ι → A) ⧸ latticeCoords A (discFrame z f) L)] :
    ∃ 𝔞 : Ideal A, ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
      (f' : R →ₐ[k] B), (IsScalarTower.toAlgHom k A B).comp f = f' →
      (IsModificationCoords B (discKer (paramTuple x f') 0) (discToPunctured x P f')
          (discFrame z f') m (extendSubmodule B (latticeCoords A (discFrame z f) L)) ↔
        𝔞 ≤ RingHom.ker (algebraMap A B)) := by
  obtain ⟨𝔞, h⟩ := exists_ideal_isModificationCoords (f := discToPunctured x P f)
    (isBandIdeal_discKer _) hc htop hμ (exists_sub_discFrame_mem hc hz f) hL
  refine ⟨𝔞, fun B _ _ _ _ f' hg => ?_⟩
  let _ : Algebra A (discRing (paramTuple x f')) :=
    ((algebraMap B (discRing (paramTuple x f'))).comp (algebraMap A B)).toAlgebra
  let _ : Algebra (discRing (paramTuple x f)) (discRing (paramTuple x f')) :=
    (discHom (paramTuple_comp hg)).toRingHom.toAlgebra
  let _ : Module A ((discTorsor x P f').rows c) := Module.compHom _ (algebraMap A B)
  have : IsScalarTower A B ((discTorsor x P f').rows c) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨φ, φE, hφ, hφE, hQC⟩ := exists_isQuotientChange_discChange (x := x) (P := P)
    (c := c) hc hg (2 * m)
  have hframe : φE ∘ discFrame z f = discFrame z f' := funext fun i =>
    (hφE _).trans (mapRows_discFrame z hg i)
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
  have h' := h B _ (puncturedRing (paramTuple x f')) (discTorsor x P f') (puncturedTorsor x P f')
    (discKer (paramTuple x f') 0) φ (discHom (paramTuple_comp hg))
    (puncturedHom (paramTuple_comp hg)) (discToPunctured x P f') (discChange x P hg)
    (puncturedChange x P hg) φE (isBandIdeal_discKer _) (map_discKer_discHom _) hφ (fun _ => rfl)
    (fun s => puncturedHom_algebraMap _ s) (puncturedChange_comm x P hg) hφE hQC hθ
  rwa [hframe] at h'

end ClassicalLanglands

namespace LanglandsStatement.Modification

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {n : ℕ} {c : Fin n → Fin n → H} {ι : Type u} [Fintype ι]
  {z : ι → (discTorsor x P (AlgHom.id k R)).rows c} {m : ℕ}

/-- **The coordinates of bounded modifications form a closed condition on the parameters.** -/
theorem exists_ideal_isCoords (hc : FDComod.IsComatrix (k := k) c)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => c p.1 p.2) = ⊤)
    {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    (hz : ∀ v, ∃ r, v - Fintype.linearCombination R z r ∈
      discKer (paramTuple x (AlgHom.id k R)) 0 ^ (2 * m) •
        (⊤ : Submodule (discRing (paramTuple x (AlgHom.id k R)))
          ((discTorsor x P (AlgHom.id k R)).rows c)))
    (A : Type u) [CommRing A] [Algebra k A] (f : R →ₐ[k] A) (N : Submodule A (ι → A))
    [Module.Projective A ((ι → A) ⧸ N)] :
    ∃ 𝔞 : Ideal A, ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
      (f' : R →ₐ[k] B), (IsScalarTower.toAlgHom k A B).comp f = f' →
      ((∃ M : Modification B x P, M.map = f' ∧ M.IsCoords z m (extendSubmodule B N)) ↔
        𝔞 ≤ RingHom.ker (algebraMap A B)) := by
  classical
  have : Algebra.FinitePresentation k H :=
    Algebra.FinitePresentation.of_finiteType.1 ⟨⟨Finset.univ.image fun p : Fin n × Fin n =>
      c p.1 p.2, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact htop⟩⟩
  obtain ⟨𝔞₁, h₁⟩ := exists_ideal_isLatticeCoords_discFrame hc hz f N
  -- over the closed part where the coordinates are those of a lattice
  let f₁ : R →ₐ[k] A ⧸ 𝔞₁ := (IsScalarTower.toAlgHom k A (A ⧸ 𝔞₁)).comp f
  obtain ⟨L₁, hL₁, hN₁⟩ := (h₁ (A ⧸ 𝔞₁) f₁ rfl).2 (by
    rw [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker])
  have : Module.Projective (A ⧸ 𝔞₁)
      ((ι → A ⧸ 𝔞₁) ⧸ latticeCoords (A ⧸ 𝔞₁) (discFrame z f₁) L₁) := by
    rw [hN₁]
    exact Grassmannian.projective_quotient_extendSubmodule N _
  obtain ⟨𝔞₂, h₂⟩ := exists_ideal_isModificationCoords_discFrame hc htop hμ hz f₁ hL₁
  refine ⟨𝔞₂.comap (Ideal.Quotient.mk 𝔞₁), fun B _ _ _ _ f' hg => ?_⟩
  have hle : 𝔞₁ ≤ 𝔞₂.comap (Ideal.Quotient.mk 𝔞₁) := fun a ha => by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 ha]
    exact zero_mem _
  -- the test where the first condition holds
  have key : 𝔞₁ ≤ RingHom.ker (algebraMap A B) →
      (IsModificationCoords B (discKer (paramTuple x f') 0) (discToPunctured x P f')
          (discFrame z f') m (extendSubmodule B N) ↔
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
  · rintro ⟨M, rfl, hM⟩
    have h := hM.isModificationCoords
    obtain ⟨Q, g, h1, h2, hN⟩ := id h
    exact (key ((h₁ B M.map hg).1 ⟨_, smul_top_le_comap h2, hN.symm⟩)).1 h
  · intro h
    obtain ⟨Q, g, h1, h2, hN⟩ := (key (hle.trans h)).2 h
    obtain ⟨T, off, e, he, hmod⟩ := exists_of_affineTorsor f' Q g
    exact ⟨⟨f', T, off⟩, rfl, ⟨Q, e, he⟩, g, hmod, h1, h2, hN⟩

end LanglandsStatement.Modification
