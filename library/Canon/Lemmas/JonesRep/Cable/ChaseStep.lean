import Canon.Lemmas.JonesRep.Cable.Chase
import Canon.Lemmas.JonesRep.Cable.FaceSector
import Canon.Lemmas.JonesRep.Cable.FaceSpectrum

/-!
# The step of the induction on the number of steps, from tables

For a face model, the claim `JonesRep.Face.Dense` for `n + 1` steps gives the traceless
skew-Hermitian matrices of every block of every sector for `n + 2` steps
(`Canon.Lemmas.JonesRep.Cable.FaceSector`). The chase
(`Canon.Lemmas.JonesRep.Cable.Chase`) spreads them over a sector from combinatorial data, and
the sectors are then decoupled. This file puts the two together.

* `JonesRep.Face.Dense.succ_of_chase`: the step for a face model whose last generator is unitary
  and has the matrix of the products `u a ℓ x * u a ℓ y` among its polynomials. Every sector is
  asked to have at most one walk, or one block, or the data of the chase, or to be known
  otherwise; every pair of sectors is asked to be separated.
* `JonesRep.Cable.dense_succ_of_table`: the same for the coarse model of cables, where the
  polynomial is provided by `JonesRep.Cable.exists_topGen_eq_aeval`.
-/

namespace JonesRep.Face

open Matrix Polynomial

variable {r : ℕ} {adm : ℕ → ℕ → Prop} [DecidableRel adm] {B : ℕ → ℕ → ℕ → ℕ → ℂ} {n : ℕ}

/-- **The step, from the chase.** Suppose the claim of the induction holds for `n + 1` steps,
the last generator for `n + 2` steps is unitary in every sector, and the matrix of the products
`u a ℓ x * u a ℓ y` at the last place is a polynomial in it. Suppose every sector has at most
one walk, or a single block, or the data of the chase (a block `c₀` with at least three walks,
a vertex `a₀` with walks to it whose only common neighbour with `ℓ` is `c₀`, a vertex `a₁` with
walks to it that is a neighbour of all blocks, with `u a₁ ℓ x ≠ 0` at the common neighbours `x`
of `a₁` and `ℓ`, and at most one block with a single walk), or is known to carry all traceless
skew-Hermitian matrices. If any two sectors are separated, the claim holds for `n + 2` steps. -/
theorem Dense.succ_of_chase (hd : Dense r adm B (n + 1))
    (hG : ∀ ℓ : Fin r, gen r adm B (n + 2) ℓ n ∈ unitaryGroup (Walk r adm (n + 2) ℓ) ℂ)
    {u : ℕ → ℕ → ℕ → ℝ}
    (hT : ∀ ℓ : Fin r, ∃ q : ℂ[X],
      gen r adm (fun a d x y => ((u a d x * u a d y : ℝ) : ℂ)) (n + 2) ℓ n =
        aeval (gen r adm B (n + 2) ℓ n) q)
    (hsec : ∀ ℓ : Fin r, Fintype.card (Walk r adm (n + 2) ℓ) ≤ 1 ∨
      (∀ p q : Walk r adm (n + 2) ℓ, p.vertex (n + 1) = q.vertex (n + 1)) ∨
      (∃ c₀ a₀ a₁ : ℕ, adm c₀ ℓ ∧ 3 ≤ Fintype.card (Walk r adm (n + 1) c₀) ∧ adm a₀ c₀ ∧
        Nonempty (Walk r adm n a₀) ∧ (∀ x, adm a₀ x → adm x ℓ → x = c₀) ∧ adm a₁ c₀ ∧
        Nonempty (Walk r adm n a₁) ∧ (∀ x, adm a₁ x → adm x ℓ → u a₁ ℓ x ≠ 0) ∧
        (∀ x, adm x ℓ → Nonempty (Walk r adm (n + 1) x) → adm a₁ x) ∧
        ∀ x x', adm x ℓ → adm x' ℓ → Fintype.card (Walk r adm (n + 1) x) = 1 →
          Fintype.card (Walk r adm (n + 1) x') = 1 → x = x') ∨
      ∀ Z : Matrix (Walk r adm (n + 2) ℓ) (Walk r adm (n + 2) ℓ) ℂ, Zᴴ = -Z → Z.trace = 0 →
        Z ∈ sectorImage r adm B (n + 2) ℓ)
    (hsep : ∀ ℓ ℓ' : Fin r, ℓ ≠ ℓ' →
      Fintype.card (Walk r adm (n + 2) ℓ) ≠ Fintype.card (Walk r adm (n + 2) ℓ') ∨
      Fintype.card (Walk r adm (n + 2) ℓ) ≤ 1 ∨ Fintype.card (Walk r adm (n + 2) ℓ') ≤ 1 ∨
      (∃ a : Fin r, 2 ≤ Fintype.card (Walk r adm (n + 1) a) ∧ adm a ℓ ∧ ¬ adm a ℓ') ∨
      (∃ a : Fin r, 2 ≤ Fintype.card (Walk r adm (n + 1) a) ∧ ¬ adm a ℓ ∧ adm a ℓ') ∨
      (∃ X ∈ su r adm B (n + 2), X ℓ ≠ 0 ∧ X ℓ' = 0) ∨
        ∃ X ∈ su r adm B (n + 2), X ℓ = 0 ∧ X ℓ' ≠ 0) :
    Dense r adm B (n + 2) := by
  refine hd.succ_of_sectorImage (fun ℓ Z hZ hZt => ?_) hsep
  have hblock : ∀ p q : Walk r adm (n + 2) ℓ, p.vertex (n + 1) = q.vertex (n + 1) → p ≠ q →
      Linked (sectorImage r adm B (n + 2) ℓ) p q := fun p q h hpq =>
    hd.linked_of_vertex_eq ℓ hpq h
  rcases hsec ℓ with h | h | ⟨c₀, a₀, a₁, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ | h
  · exact mem_sectorImage_of_card_le_one h hZt
  · exact mem_of_forall_vertex_eq (lieClosed_sectorImage ℓ) hblock h Z hZ hZt
  · exact chase (lieClosed_sectorImage ℓ) (hG ℓ)
      (fun X hX => gen_conj_mem_sectorImage (le_refl _) hG ℓ hX) (hT ℓ) hblock ℓ.2 h1 h2 h3 h4
      h5 h6 h7 h8 h9 h10 Z hZ hZt
  · exact h Z hZ hZt

end JonesRep.Face

namespace JonesRep.Cable

open Matrix Face

variable {r m n : ℕ} {μ : ℕ → ℂ}

/-- **The step for the coarse model of cables.** Suppose the crossing of two cables acts on the
cable space of two cables from `1` to `2 m + 1 - 2 j` by the scalar `μ j`, for all `j ≤ m`, with
`μ 0 = A^{-m²}` different from the other `μ j`, and the claim of the induction holds for `n + 1`
cables. Suppose every sector of `n + 2` cables has at most one coarse walk, or a single block, or
the data of the chase (a block `c₀` with at least three walks, a vertex `a₀` with walks to it
whose only common neighbour with `ℓ` is `c₀`, a vertex `a₁` with walks to it that is a neighbour
of all blocks and has the top channel with `ℓ`, and at most one block with a single walk), or is
known to carry all traceless skew-Hermitian matrices. If any two sectors are separated, the
claim holds for `n + 2` cables. -/
theorem dense_succ_of_table
    (H2 : ∀ j, j ≤ m → ∀ w ∈ cableSpace r m 2 (2 * m + 1 - 2 * j),
      cableBraid r m 2 (2 * m + 1 - 2 * j) 0 *ᵥ w = μ j • w)
    (hm : 0 < m) (hμ0 : μ 0 = (kauffmanA r)⁻¹ ^ (m * m)) (hμ : ∀ j, 0 < j → j ≤ m → μ j ≠ μ 0)
    (hd : Dense r (Adm r m) (lastBlock r m) (n + 1))
    (hsec : ∀ ℓ : Fin r, Fintype.card (CPath r m (n + 2) ℓ) ≤ 1 ∨
      (∀ p q : CPath r m (n + 2) ℓ, p.vertex (n + 1) = q.vertex (n + 1)) ∨
      (∃ c₀ a₀ a₁ : ℕ, Adm r m c₀ ℓ ∧ 3 ≤ Fintype.card (CPath r m (n + 1) c₀) ∧ Adm r m a₀ c₀ ∧
        Nonempty (CPath r m n a₀) ∧ (∀ x, Adm r m a₀ x → Adm r m x ℓ → x = c₀) ∧
        Adm r m a₁ c₀ ∧ Nonempty (CPath r m n a₁) ∧ TopAdm r m a₁ ℓ ∧
        (∀ x, Adm r m x ℓ → Nonempty (CPath r m (n + 1) x) → Adm r m a₁ x) ∧
        ∀ x x', Adm r m x ℓ → Adm r m x' ℓ → Fintype.card (CPath r m (n + 1) x) = 1 →
          Fintype.card (CPath r m (n + 1) x') = 1 → x = x') ∨
      ∀ Z : Matrix (CPath r m (n + 2) ℓ) (CPath r m (n + 2) ℓ) ℂ, Zᴴ = -Z → Z.trace = 0 →
        Z ∈ sectorImage r (Adm r m) (lastBlock r m) (n + 2) ℓ)
    (hsep : ∀ ℓ ℓ' : Fin r, ℓ ≠ ℓ' →
      Fintype.card (CPath r m (n + 2) ℓ) ≠ Fintype.card (CPath r m (n + 2) ℓ') ∨
      Fintype.card (CPath r m (n + 2) ℓ) ≤ 1 ∨ Fintype.card (CPath r m (n + 2) ℓ') ≤ 1 ∨
      (∃ a : Fin r, 2 ≤ Fintype.card (CPath r m (n + 1) a) ∧ Adm r m a ℓ ∧ ¬ Adm r m a ℓ') ∨
      (∃ a : Fin r, 2 ≤ Fintype.card (CPath r m (n + 1) a) ∧ ¬ Adm r m a ℓ ∧ Adm r m a ℓ') ∨
      (∃ X ∈ su r (Adm r m) (lastBlock r m) (n + 2), X ℓ ≠ 0 ∧ X ℓ' = 0) ∨
        ∃ X ∈ su r (Adm r m) (lastBlock r m) (n + 2), X ℓ = 0 ∧ X ℓ' ≠ 0) :
    Dense r (Adm r m) (lastBlock r m) (n + 2) := by
  refine Dense.succ_of_chase (u := topVec r m) hd (fun ℓ => gen_mem_unitaryGroup le_rfl)
    (fun ℓ => exists_topGen_eq_aeval H2 hm hμ0 hμ le_rfl) (fun ℓ => ?_) hsep
  rcases hsec ℓ with h | h | ⟨c₀, a₀, a₁, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨c₀, a₀, a₁, h1, h2, h3, h4, h5, h6, h7,
      fun x hx hx' => topVec_ne_zero h8 hx hx', h9, h10⟩))
  · exact Or.inr (Or.inr (Or.inr h))

end JonesRep.Cable
