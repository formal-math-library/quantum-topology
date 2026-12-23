import Canon.Lemmas.JonesRep.Cable.FaceRep
import Canon.Lemmas.JonesRep.SeedJoint

/-!
# Density of a face model from seeds in its sectors

For a face model whose generators are unitary, `JonesRep.Face.dense_of_sectors` reduces the
claim `JonesRep.Face.Dense` to two properties of each sector with at least two walks, and to a
count:

* a word `G_0 ^ e * star G_1 ^ e` in the first two generators has no power that is a scalar;
* every real Lie algebra of skew-Hermitian matrices on the sector that is normalised by the
  generators and contains a matrix that is not a scalar contains all traceless skew-Hermitian
  matrices;
* two different sectors with at least two walks have different numbers of walks.

This is `JonesRep.single_mem_lieSet_of_sectors` for the closure of the face model.
-/

namespace JonesRep.Face

open Matrix
open scoped Matrix.Norms.L2Operator

variable {r : ℕ} {adm : ℕ → ℕ → Prop} [DecidableRel adm] {B : ℕ → ℕ → ℕ → ℕ → ℂ} {n : ℕ}

/-- If the generators of a face model are unitary in every sector, so are all elements of its
closure. -/
theorem star_mul_self_of_mem_closure (hbr : ∀ ℓ : Fin r, IsBraided r adm B n ℓ)
    {h : Alg r adm n} (hh : h ∈ closure r adm B n) : star h * h = 1 := by
  let U : Submonoid (Alg r adm n) :=
    { carrier := {h | star h * h = 1}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        change star (a * b) * (a * b) = 1
        rw [star_mul, mul_assoc, ← mul_assoc (star a), ha, one_mul, hb] }
  have hU : IsClosed (U : Set (Alg r adm n)) :=
    isClosed_eq (continuous_star.mul continuous_id) continuous_const
  have hle : closure r adm B n ≤ U := by
    refine Submonoid.topologicalClosure_minimal _ (Submonoid.closure_le.2 ?_) hU
    rintro _ (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · funext ℓ
      exact Matrix.mem_unitaryGroup_iff'.1 ((hbr ℓ).mem_unitaryGroup k hk)
    · change star (star (braid r adm B n k)) * star (braid r adm B n k) = 1
      rw [star_star]
      funext ℓ
      exact Matrix.mem_unitaryGroup_iff.1 ((hbr ℓ).mem_unitaryGroup k hk)
  exact hle hh

/-- **Density of a face model from seeds in its sectors.** Let the generators of a face model
on walks of `n ≥ 3` steps be unitary in every sector. Suppose that in every sector with at
least two walks some word `G_0 ^ e * star G_1 ^ e` in the first two generators has no power
that is a scalar, and that every real subspace of skew-Hermitian matrices on the sector that is
closed under commutators, stable under conjugation by the generators and their adjoints, and
contains a matrix that is not a scalar, contains all traceless skew-Hermitian matrices. If two
different sectors never have the same number of walks, unless one of them has at most one walk,
then the claim `Dense` holds for walks of `n` steps. -/
theorem dense_of_sectors (hn : 3 ≤ n) (hbr : ∀ ℓ : Fin r, IsBraided r adm B n ℓ)
    (hsector : ∀ ℓ : Fin r, 2 ≤ Fintype.card (Walk r adm n ℓ) →
      (∃ e : ℕ, ∀ k : ℕ, 0 < k → ∀ c : ℂ,
        (gen r adm B n ℓ 0 ^ e * star (gen r adm B n ℓ 1) ^ e) ^ k ≠
          c • (1 : Matrix (Walk r adm n ℓ) (Walk r adm n ℓ) ℂ)) ∧
      ∀ L : Submodule ℝ (Matrix (Walk r adm n ℓ) (Walk r adm n ℓ) ℂ), LieClosed L →
        (∀ X ∈ L, Xᴴ = -X) →
        (∀ k, k + 2 ≤ n → ∀ X ∈ L, gen r adm B n ℓ k * X * (gen r adm B n ℓ k)ᴴ ∈ L ∧
          (gen r adm B n ℓ k)ᴴ * X * gen r adm B n ℓ k ∈ L) →
        (∃ X ∈ L, ∀ c : ℂ, X ≠ c • (1 : Matrix (Walk r adm n ℓ) (Walk r adm n ℓ) ℂ)) →
        ∀ W : Matrix (Walk r adm n ℓ) (Walk r adm n ℓ) ℂ, Wᴴ = -W → W.trace = 0 → W ∈ L)
    (hcard : ∀ ℓ ℓ' : Fin r, ℓ ≠ ℓ' →
      Fintype.card (Walk r adm n ℓ) ≠ Fintype.card (Walk r adm n ℓ') ∨
        Fintype.card (Walk r adm n ℓ) ≤ 1 ∨ Fintype.card (Walk r adm n ℓ') ≤ 1) :
    Dense r adm B n := by
  intro ℓ X hX hX0
  refine single_mem_lieSet_of_sectors (H := closure r adm B n) isClosed_closure
    (fun h hh => star_mul_self_of_mem_closure hbr hh) (fun i hi => ?_) hcard ℓ X hX hX0
  obtain ⟨⟨e, he⟩, hgen⟩ := hsector i hi
  refine ⟨⟨braid r adm B n 0 ^ e * star (braid r adm B n 1) ^ e,
    mul_mem (pow_mem (braid_mem (by omega)) e) (pow_mem (star_braid_mem (by omega)) e), he⟩,
    fun L hL hLs hLc hLn W hW hWt => hgen L hL hLs (fun k hk X hX => ⟨?_, ?_⟩) hLn W hW hWt⟩
  · exact hLc _ (braid_mem hk) (star_braid_mem hk) X hX
  · have h1 := hLc _ (star_braid_mem hk)
      (by rw [star_star]; exact braid_mem hk) X hX
    have h2 : star (braid r adm B n k) i = (gen r adm B n i k)ᴴ := rfl
    rwa [h2, conjTranspose_conjTranspose] at h1

end JonesRep.Face
