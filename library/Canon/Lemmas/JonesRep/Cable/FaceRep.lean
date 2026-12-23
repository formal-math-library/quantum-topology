import Canon.Lemmas.JonesRep.Cable.Face
import Canon.Lemmas.JonesRep.Density
import Canon.Lemmas.Braid.Basic

/-!
# The braid group representations of a face model

When the generators of a sector of a face model are unitary and satisfy the braid relations,
they define a unitary representation of the braid group on the functions on the walks of the
sector. If the claim `JonesRep.Face.Dense` of the induction holds, the closure of the image of
the braid group in this representation contains the special unitary group.

* `JonesRep.Face.IsBraided r adm B n ℓ`: the generators `k + 2 ≤ n` of the sector `ℓ` are
  unitary and satisfy the braid relations.
* `JonesRep.Face.IsBraided.hom`, `JonesRep.Face.IsBraided.rep`: the homomorphism from the braid
  group to the unitary matrices on the walks, and the representation on the functions on the
  walks.
* `JonesRep.Face.IsBraided.closureContainsSU_rep`: density of the representation from
  `JonesRep.Face.Dense`.
-/

namespace JonesRep.Face

open Braid Matrix

variable {r : ℕ} {adm : ℕ → ℕ → Prop} [DecidableRel adm] {B : ℕ → ℕ → ℕ → ℕ → ℂ} {n ℓ : ℕ}

variable (r adm B n ℓ) in
/-- The generators `k + 2 ≤ n` of the sector `ℓ` of a face model are unitary matrices and
satisfy the braid relations: generators that are not neighbours commute, and neighbours satisfy
the braid relation. -/
structure IsBraided : Prop where
  mem_unitaryGroup : ∀ k, k + 2 ≤ n →
    gen r adm B n ℓ k ∈ Matrix.unitaryGroup (Walk r adm n ℓ) ℂ
  comm : ∀ k k', k + 2 ≤ k' → k' + 2 ≤ n →
    gen r adm B n ℓ k * gen r adm B n ℓ k' = gen r adm B n ℓ k' * gen r adm B n ℓ k
  braid : ∀ k, k + 3 ≤ n →
    gen r adm B n ℓ k * gen r adm B n ℓ (k + 1) * gen r adm B n ℓ k =
      gen r adm B n ℓ (k + 1) * gen r adm B n ℓ k * gen r adm B n ℓ (k + 1)

namespace IsBraided

/-- The generators of a sector of a face model as a homomorphism from the braid group to the
group of unitary matrices on the walks of the sector: the Artin generator `σ i` goes to the
generator `i` of the face model. -/
noncomputable def hom (h : IsBraided r adm B n ℓ) :
    BraidGroup n →* Matrix.unitaryGroup (Walk r adm n ℓ) ℂ :=
  BraidGroup.lift
    (fun i => (⟨gen r adm B n ℓ i, h.mem_unitaryGroup i (by omega)⟩ :
      Matrix.unitaryGroup (Walk r adm n ℓ) ℂ))
    (fun i j hij => Subtype.ext (h.comm i j hij (by omega)))
    (fun i j hij => Subtype.ext (by
      have hj : (j : ℕ) = i + 1 := hij.symm
      change gen r adm B n ℓ i * gen r adm B n ℓ j * gen r adm B n ℓ i =
        gen r adm B n ℓ j * gen r adm B n ℓ i * gen r adm B n ℓ j
      rw [hj]
      exact h.braid i (by omega)))

/-- The unitary matrix of an Artin generator is the generator of the face model. -/
@[simp]
theorem hom_σ (h : IsBraided r adm B n ℓ) (i : Fin (n - 1)) :
    (h.hom (BraidGroup.σ i) : Matrix (Walk r adm n ℓ) (Walk r adm n ℓ) ℂ) =
      gen r adm B n ℓ i := by
  unfold hom
  rw [BraidGroup.lift_σ]

/-- The action of the braid group `B_n` on the complex functions on the walks of a sector of a
face model whose generators are unitary and satisfy the braid relations: the Artin generator
`σ i` acts by multiplication of column vectors by the generator `i` of the face model. -/
noncomputable def rep (h : IsBraided r adm B n ℓ) :
    Representation ℂ (BraidGroup n) (Walk r adm n ℓ → ℂ) where
  toFun b := Matrix.toLin' (h.hom b : Matrix (Walk r adm n ℓ) (Walk r adm n ℓ) ℂ)
  map_one' := by
    rw [map_one, Matrix.UnitaryGroup.one_val, Matrix.toLin'_one]
    rfl
  map_mul' a b := by
    rw [map_mul, Matrix.UnitaryGroup.mul_val, Matrix.toLin'_mul]
    rfl

/-- The operator of a braid on a sector is multiplication by its unitary matrix. -/
theorem rep_apply (h : IsBraided r adm B n ℓ) (b : BraidGroup n) :
    h.rep b = Matrix.toLin' (h.hom b : Matrix (Walk r adm n ℓ) (Walk r adm n ℓ) ℂ) :=
  rfl

/-- An Artin generator acts on a sector by the generator of the face model. -/
@[simp]
theorem rep_σ (h : IsBraided r adm B n ℓ) (i : Fin (n - 1)) :
    h.rep (BraidGroup.σ i) = Matrix.toLin' (gen r adm B n ℓ i) := by
  rw [rep_apply, hom_σ]

/-- Every product of generators of a sector and their adjoints is the matrix of a braid. -/
theorem sectorMonoid_subset_range (h : IsBraided r adm B n ℓ) :
    (sectorMonoid r adm B n ℓ : Set (Matrix (Walk r adm n ℓ) (Walk r adm n ℓ) ℂ)) ⊆
      Set.range fun b : BraidGroup n =>
        (h.hom b : Matrix (Walk r adm n ℓ) (Walk r adm n ℓ) ℂ) := by
  have hle : sectorMonoid r adm B n ℓ ≤
      MonoidHom.mrange ((Matrix.unitaryGroup (Walk r adm n ℓ) ℂ).subtype.comp h.hom) := by
    unfold sectorMonoid
    rw [Submonoid.closure_le]
    rintro _ (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact ⟨BraidGroup.σ ⟨k, by have : k + 2 ≤ n := hk; omega⟩, h.hom_σ _⟩
    · refine ⟨(BraidGroup.σ ⟨k, by have : k + 2 ≤ n := hk; omega⟩)⁻¹, ?_⟩
      change ((h.hom (BraidGroup.σ ⟨k, _⟩)⁻¹ : Matrix.unitaryGroup (Walk r adm n ℓ) ℂ) :
        Matrix (Walk r adm n ℓ) (Walk r adm n ℓ) ℂ) = star (gen r adm B n ℓ k)
      rw [map_inv, Matrix.UnitaryGroup.inv_val, hom_σ]
  intro M hM
  obtain ⟨b, hb⟩ := hle hM
  exact ⟨b, hb⟩

/-- If the claim of the induction holds for a face model on walks of `n` steps, the closure of
the image of the braid group in every sector whose generators are unitary and satisfy the braid
relations contains the special unitary group. -/
theorem closureContainsSU_rep (h : IsBraided r adm B n ℓ) (hd : Dense r adm B n) :
    ClosureContainsSU h.rep := by
  classical
  let e : Walk r adm n ℓ ≃ Fin (Fintype.card (Walk r adm n ℓ)) := Fintype.equivFin _
  let b : Module.Basis (Fin (Fintype.card (Walk r adm n ℓ))) ℂ (Walk r adm n ℓ → ℂ) :=
    (Pi.basisFun ℂ (Walk r adm n ℓ)).reindex e
  have hmat : ∀ g : BraidGroup n, LinearMap.toMatrix b b (h.rep g) =
      (h.hom g : Matrix (Walk r adm n ℓ) (Walk r adm n ℓ) ℂ).submatrix e.symm e.symm := by
    intro g
    ext i j
    rw [LinearMap.toMatrix_apply, rep_apply]
    simp [b, Matrix.toLin'_apply]
  have hunit : ∀ g : BraidGroup n,
      LinearMap.toMatrix b b (h.rep g) ∈
        unitaryGroup (Fin (Fintype.card (Walk r adm n ℓ))) ℂ := by
    intro g
    rw [hmat, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.1 (h.hom g).2, Matrix.submatrix_one_equiv]
  refine ⟨_, b, hunit, fun u hu => ?_⟩
  by_cases hℓ : ℓ < r
  · obtain ⟨hu1, hu2⟩ := Matrix.mem_specialUnitaryGroup_iff.1 hu
    have hu' : u.submatrix e e ∈ specialUnitaryGroup (Walk r adm n ℓ) ℂ := by
      rw [Matrix.mem_specialUnitaryGroup_iff]
      refine ⟨?_, ?_⟩
      · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
          ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.1 hu1,
          Matrix.submatrix_one_equiv]
      · rw [Matrix.det_submatrix_equiv_self, hu2]
    have h1 := hd.mem_closure ⟨ℓ, hℓ⟩ hu'
    have h2 := closure_mono h.sectorMonoid_subset_range h1
    have hcont : Continuous fun M : Matrix (Walk r adm n ℓ) (Walk r adm n ℓ) ℂ =>
        M.submatrix e.symm e.symm := continuous_id.matrix_submatrix _ _
    have h3 : (u.submatrix e e).submatrix e.symm e.symm ∈ _ :=
      image_closure_subset_closure_image hcont ⟨_, h2, rfl⟩
    have e1 : (u.submatrix e e).submatrix e.symm e.symm = u := by
      ext i j
      simp
    rw [e1, ← Set.range_comp] at h3
    have e2 : (fun g : BraidGroup n => LinearMap.toMatrix b b (h.rep g)) =
        (fun M : Matrix (Walk r adm n ℓ) (Walk r adm n ℓ) ℂ => M.submatrix e.symm e.symm) ∘
          fun g : BraidGroup n =>
            (h.hom g : Matrix (Walk r adm n ℓ) (Walk r adm n ℓ) ℂ) :=
      funext hmat
    rw [e2]
    exact h3
  · have : IsEmpty (Walk r adm n ℓ) := ⟨fun c => hℓ (by
      have h1 := c.2.2.1
      have h2 := (c.1 (Fin.last n)).isLt
      omega)⟩
    have : IsEmpty (Fin (Fintype.card (Walk r adm n ℓ))) := e.symm.isEmpty
    exact subset_closure ⟨1, Subsingleton.elim _ _⟩

end IsBraided

end JonesRep.Face
