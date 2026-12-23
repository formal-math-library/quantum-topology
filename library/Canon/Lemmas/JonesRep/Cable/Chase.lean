import Canon.Lemmas.JonesRep.Cable.FaceSector
import Canon.Lemmas.JonesRep.SuChase

/-!
# The chase in a sector of a face model

The walks of `n + 2` steps to a vertex `ℓ` of a face model are grouped into blocks by their
vertex before the last step, and the last generator changes this vertex only. Let `L` be a real
subspace of matrices on these walks, closed under commutators, that contains the root vectors of
every pair of walks in one block, and is normalised by the last generator `G`, a unitary matrix.
Let the matrix `T` of the products `u a ℓ x * u a ℓ y` at the last place be a polynomial in `G`
(for the cables of the path model, `T` is the projector on the top channel). Suppose that

* a block `c₀` has at least three walks;
* some vertex `a₀` with walks to it has `c₀` as its only common neighbour with `ℓ`, so that `G`
  fixes the line of a walk through `a₀` and `c₀`;
* some vertex `a₁` with walks to it is a neighbour of every block, with `u a₁ ℓ x ≠ 0` for all
  common neighbours `x` of `a₁` and `ℓ`;
* at most one block is a single walk.

Then `L` contains every traceless skew-Hermitian matrix (`JonesRep.Face.chase`). The walks
through `a`, `x`, `ℓ` are `JonesRep.Face.Walk.snoc₂`. A sector with a single block needs no
chase (`JonesRep.Face.mem_of_forall_vertex_eq`).
-/

namespace JonesRep.Face

open Matrix Polynomial

variable {r : ℕ} {adm : ℕ → ℕ → Prop} {n ℓ a x : ℕ}

/-- A walk to `a` followed by the two steps from `a` to `x` and from `x` to `ℓ`. -/
def Walk.snoc₂ (c : Walk r adm n a) (hx : x < r) (hax : adm a x) (hℓ : ℓ < r)
    (hxℓ : adm x ℓ) : Walk r adm (n + 2) ℓ :=
  (c.snoc hx hax).snoc hℓ hxℓ

/-- The first vertices of a walk with two more steps are those of the walk. -/
theorem Walk.vertex_snoc₂_of_le (c : Walk r adm n a) (hx : x < r) (hax : adm a x) (hℓ : ℓ < r)
    (hxℓ : adm x ℓ) {j : ℕ} (hj : j ≤ n) : (c.snoc₂ hx hax hℓ hxℓ).vertex j = c.vertex j := by
  rw [Walk.snoc₂, Walk.vertex_snoc_of_le _ _ _ (by omega), Walk.vertex_snoc_of_le _ _ _ hj]

/-- A walk to `a` followed by two more steps passes through `a` two steps before its end. -/
theorem Walk.vertex_snoc₂_self (c : Walk r adm n a) (hx : x < r) (hax : adm a x) (hℓ : ℓ < r)
    (hxℓ : adm x ℓ) : (c.snoc₂ hx hax hℓ hxℓ).vertex n = a := by
  rw [c.vertex_snoc₂_of_le hx hax hℓ hxℓ le_rfl, c.vertex_last]

/-- A walk followed by the steps to `x` and to `ℓ` passes through `x` before its last step. -/
theorem Walk.vertex_snoc₂_succ (c : Walk r adm n a) (hx : x < r) (hax : adm a x) (hℓ : ℓ < r)
    (hxℓ : adm x ℓ) : (c.snoc₂ hx hax hℓ hxℓ).vertex (n + 1) = x :=
  Walk.vertex_snoc_self _ hℓ hxℓ

/-- A walk that agrees away from the vertex before its last step with a walk to `a` followed by
two steps, and passes through `x` there, is the walk through `a`, `x`, `ℓ`. -/
theorem Walk.eq_snoc₂ (c : Walk r adm n a) (hx : x < r) (hax : adm a x) (hℓ : ℓ < r)
    (hxℓ : adm x ℓ) {q : Walk r adm (n + 2) ℓ}
    (h : ∀ j, j ≤ n → q.vertex j = c.vertex j) (hq : q.vertex (n + 1) = x) :
    q = c.snoc₂ hx hax hℓ hxℓ :=
  Walk.ext_vertex fun j hj => by
    rcases Nat.lt_or_ge j (n + 1) with hj1 | hj1
    · rw [h j (by omega), c.vertex_snoc₂_of_le hx hax hℓ hxℓ (by omega)]
    · rcases Nat.eq_or_lt_of_le hj1 with hj2 | hj2
      · rw [← hj2, hq, c.vertex_snoc₂_succ hx hax hℓ hxℓ]
      · obtain rfl : j = n + 2 := by omega
        rw [Walk.vertex_last, Walk.vertex_last]

/-- The entry of the last generator between two walks through `a` that differ in the vertex
before the last step only. -/
theorem gen_snoc₂_snoc₂ (B : ℕ → ℕ → ℕ → ℕ → ℂ) (c : Walk r adm n a) {x y : ℕ} (hx : x < r)
    (hax : adm a x) (hy : y < r) (hay : adm a y) (hℓ : ℓ < r) (hxℓ : adm x ℓ)
    (hyℓ : adm y ℓ) :
    gen r adm B (n + 2) ℓ n (c.snoc₂ hx hax hℓ hxℓ) (c.snoc₂ hy hay hℓ hyℓ) = B a ℓ x y := by
  rw [gen_apply, if_pos, c.vertex_snoc₂_self, Walk.vertex_last, c.vertex_snoc₂_succ,
    c.vertex_snoc₂_succ]
  rw [Walk.forall_ne_iff]
  intro j hj hjn
  rcases Nat.lt_or_ge j (n + 1) with hj1 | hj1
  · rw [c.vertex_snoc₂_of_le _ _ _ _ (by omega), c.vertex_snoc₂_of_le _ _ _ _ (by omega)]
  · obtain rfl : j = n + 2 := by omega
    rw [Walk.vertex_last, Walk.vertex_last]

/-- The column of the last generator at a walk through `a` and `y` is supported at the walks
through `a` that differ from it in the vertex before the last step only. -/
theorem exists_eq_snoc₂_of_gen_ne_zero {B : ℕ → ℕ → ℕ → ℕ → ℂ} (c : Walk r adm n a) {y : ℕ}
    (hy : y < r) (hay : adm a y) (hℓ : ℓ < r) (hyℓ : adm y ℓ) {q : Walk r adm (n + 2) ℓ}
    (h : gen r adm B (n + 2) ℓ n q (c.snoc₂ hy hay hℓ hyℓ) ≠ 0) :
    ∃ (z : ℕ) (hz : z < r) (haz : adm a z) (hzℓ : adm z ℓ), q = c.snoc₂ hz haz hℓ hzℓ := by
  rw [gen_apply] at h
  have h1 := (Walk.forall_ne_iff _ _ _).1 (of_not_not fun hne => h (if_neg hne))
  have h2 : ∀ j, j ≤ n → q.vertex j = c.vertex j := fun j hj => by
    rw [h1 j (by omega) (by omega), c.vertex_snoc₂_of_le _ _ _ _ hj]
  have h3 : adm a (q.vertex (n + 1)) := by
    have := q.adm_vertex (j := n) (by omega)
    rwa [h2 n le_rfl, c.vertex_last] at this
  exact ⟨q.vertex (n + 1), q.vertex_lt (by omega), h3, q.adm_last,
    Walk.eq_snoc₂ c _ _ hℓ _ h2 rfl⟩

variable [DecidableRel adm] {B : ℕ → ℕ → ℕ → ℕ → ℂ}

/-- **The chase in a sector.** Let `L` be a real subspace of matrices on the walks of `n + 2`
steps to `ℓ`, closed under commutators, that contains the root vectors of any two walks with
the same vertex before the last step and is normalised by the last generator, a unitary matrix.
Let the matrix of the products `u a ℓ x * u a ℓ y` at the last place be a polynomial in the last
generator. If the block of a vertex `c₀` has at least three walks, a vertex `a₀` with walks to
it has `c₀` as its only common neighbour with `ℓ`, a vertex `a₁` with walks to it is a neighbour
of `c₀` and of every other block, with `u a₁ ℓ x ≠ 0` for all common neighbours `x` of `a₁` and
`ℓ`, and at most one block is a single walk, then `L` contains every traceless skew-Hermitian
matrix. -/
theorem chase {L : Submodule ℝ (Matrix (Walk r adm (n + 2) ℓ) (Walk r adm (n + 2) ℓ) ℂ)}
    (hL : LieClosed L) (hG : gen r adm B (n + 2) ℓ n ∈ unitaryGroup (Walk r adm (n + 2) ℓ) ℂ)
    (hGL : ∀ X ∈ L, gen r adm B (n + 2) ℓ n * X * star (gen r adm B (n + 2) ℓ n) ∈ L)
    {u : ℕ → ℕ → ℕ → ℝ}
    (hT : ∃ q : ℂ[X], gen r adm (fun a d x y => ((u a d x * u a d y : ℝ) : ℂ)) (n + 2) ℓ n =
      aeval (gen r adm B (n + 2) ℓ n) q)
    (hblock : ∀ p q : Walk r adm (n + 2) ℓ, p.vertex (n + 1) = q.vertex (n + 1) → p ≠ q →
      Linked L p q)
    {c₀ a₀ a₁ : ℕ} (hℓ : ℓ < r) (hc₀ : adm c₀ ℓ)
    (h3 : 3 ≤ Fintype.card (Walk r adm (n + 1) c₀))
    (ha₀ : adm a₀ c₀) (hne₀ : Nonempty (Walk r adm n a₀))
    (hsing : ∀ x, adm a₀ x → adm x ℓ → x = c₀)
    (ha₁ : adm a₁ c₀) (hne₁ : Nonempty (Walk r adm n a₁))
    (hu : ∀ x, adm a₁ x → adm x ℓ → u a₁ ℓ x ≠ 0)
    (hall : ∀ x, adm x ℓ → Nonempty (Walk r adm (n + 1) x) → adm a₁ x)
    (hone : ∀ x x', adm x ℓ → adm x' ℓ → Fintype.card (Walk r adm (n + 1) x) = 1 →
      Fintype.card (Walk r adm (n + 1) x') = 1 → x = x') :
    ∀ X : Matrix (Walk r adm (n + 2) ℓ) (Walk r adm (n + 2) ℓ) ℂ, Xᴴ = -X → X.trace = 0 →
      X ∈ L := by
  classical
  obtain ⟨π₀⟩ := hne₀
  obtain ⟨π₁⟩ := hne₁
  have hc₀r : c₀ < r := by
    obtain ⟨c⟩ : Nonempty (Walk r adm (n + 1) c₀) := Fintype.card_pos_iff.1 (by omega)
    have := c.vertex_lt (j := n + 1) le_rfl
    rwa [c.vertex_last] at this
  -- the cardinality of a block
  have hcard : ∀ x, ∀ hx : x < r, adm x ℓ →
      (block r adm (n + 1) ℓ x).card = Fintype.card (Walk r adm (n + 1) x) := fun x hx hxℓ =>
    card_block (⟨x, hx⟩ : Fin r) (⟨ℓ, hℓ⟩ : Fin r) hxℓ
  let p₀ : Walk r adm (n + 2) ℓ := π₀.snoc₂ hc₀r ha₀ hℓ hc₀
  let p₁ : Walk r adm (n + 2) ℓ := π₁.snoc₂ hc₀r ha₁ hℓ hc₀
  have hp₀ : p₀ ∈ block r adm (n + 1) ℓ c₀ := mem_block.2 (π₀.vertex_snoc₂_succ _ _ _ _)
  have hp₁ : p₁ ∈ block r adm (n + 1) ℓ c₀ := mem_block.2 (π₁.vertex_snoc₂_succ _ _ _ _)
  refine forall_mem_of_chase_col hL (fun p : Walk r adm (n + 2) ℓ => p.vertex (n + 1)) hblock
    hG hGL hT (T₀ := block r adm (n + 1) ℓ c₀) ?_ ?_ ⟨p₀, hp₀, p₀, hp₀, ?_⟩ hp₁ ?_ ?_
  · rw [hcard c₀ hc₀r hc₀]
    exact h3
  · intro p hp q hq hpq
    exact hblock p q ((mem_block.1 hp).trans (mem_block.1 hq).symm) hpq
  · -- the column of the unitary generator at the walk of the singleton fibre
    intro h0
    have hcol : ∀ q, gen r adm B (n + 2) ℓ n q p₀ = 0 := by
      intro q
      by_contra hq
      obtain ⟨z, hz, haz, hzℓ, rfl⟩ := exists_eq_snoc₂_of_gen_ne_zero π₀ hc₀r ha₀ hℓ hc₀ hq
      obtain rfl : z = c₀ := hsing z haz hzℓ
      exact hq h0
    have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.1 hG) p₀) p₀
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    rw [Finset.sum_eq_zero fun q _ => by rw [hcol q, mul_zero]] at h1
    exact zero_ne_one h1
  · -- the column of the top matrix at the walk of the full fibre meets every block
    intro p
    have hx : p.vertex (n + 1) < r := p.vertex_lt (Nat.le_succ _)
    have hxℓ : adm (p.vertex (n + 1)) ℓ := p.adm_last
    have hax : adm a₁ (p.vertex (n + 1)) := hall _ hxℓ ⟨p.init _ rfl⟩
    refine ⟨π₁.snoc₂ hx hax hℓ hxℓ, π₁.vertex_snoc₂_succ _ _ _ _, ?_⟩
    rw [gen_snoc₂_snoc₂]
    exact_mod_cast mul_ne_zero (hu _ hax hxℓ) (hu _ ha₁ hc₀)
  · -- at most one block is a single walk
    intro p q hp hq
    have hone' : ∀ p : Walk r adm (n + 2) ℓ,
        (∀ p' : Walk r adm (n + 2) ℓ, p'.vertex (n + 1) = p.vertex (n + 1) → p' = p) →
        Fintype.card (Walk r adm (n + 1) (p.vertex (n + 1))) = 1 := by
      intro p hp
      rw [← hcard _ (p.vertex_lt (Nat.le_succ _)) p.adm_last, Finset.card_eq_one]
      refine ⟨p, Finset.eq_singleton_iff_unique_mem.2 ⟨mem_block.2 rfl, fun p' hp' => ?_⟩⟩
      exact hp p' (mem_block.1 hp')
    exact hq p (hone _ _ p.adm_last q.adm_last (hone' p hp) (hone' q hq))

/-- **A sector with one block.** If all walks of a sector pass through the same vertex before
their last step, a real subspace of matrices on these walks that is closed under commutators and
contains the root vectors of any two walks with the same vertex before the last step contains
every traceless skew-Hermitian matrix. -/
theorem mem_of_forall_vertex_eq {m : ℕ}
    {L : Submodule ℝ (Matrix (Walk r adm (m + 1) ℓ) (Walk r adm (m + 1) ℓ) ℂ)}
    (hL : LieClosed L)
    (hblock : ∀ p q : Walk r adm (m + 1) ℓ, p.vertex m = q.vertex m → p ≠ q → Linked L p q)
    (h : ∀ p q : Walk r adm (m + 1) ℓ, p.vertex m = q.vertex m) :
    ∀ X : Matrix (Walk r adm (m + 1) ℓ) (Walk r adm (m + 1) ℓ) ℂ, Xᴴ = -X → X.trace = 0 →
      X ∈ L :=
  fun _ hX htr => mem_of_linked hL (T := Finset.univ)
    (fun j _ k _ hjk => hblock j k (h j k) hjk) hX htr
    fun a b _ => ⟨Finset.mem_univ a, Finset.mem_univ b⟩

end JonesRep.Face
