import Canon.Lemmas.JonesRep.Cable.Face

/-!
# The tower of a face model: one more step

The walks of `n + 1` steps to a vertex `ℓ` on a graph are the walks of `n` steps to a neighbour
`a` of `ℓ`, followed by the step from `a` to `ℓ` (`JonesRep.Face.walkSuccEquiv`). In this
decomposition a family of matrices on the walks of `n` steps acts on the walks of `n + 1` steps
through their first `n` steps, as a block diagonal matrix (`JonesRep.Face.succ`). This is a
homomorphism of algebras that preserves adjoints (`JonesRep.Face.succHom`,
`JonesRep.Face.succ_star`); it carries the generator `k` with `k + 2 ≤ n` to the generator `k`
(`JonesRep.Face.succ_braid`), hence the closure of the monoid of the generators into the
closure one level up (`JonesRep.Face.succ_mem_closure`) and the Lie algebra into the Lie algebra
(`JonesRep.Face.succ_mem_lie`).

The image of a family concentrated in the sector `a` is, on the walks to `ℓ`, the given matrix
on the walks that pass through `a` before the last step, and zero elsewhere
(`JonesRep.Face.succ_single_apply`); conversely every matrix on the walks to `ℓ` whose entries
vanish off the walks through `a` arises so (`JonesRep.Face.exists_succ_single_eq`).
-/

namespace JonesRep.Face

open NormedSpace Matrix
open scoped Matrix.Norms.L2Operator

variable {r : ℕ} {adm : ℕ → ℕ → Prop} {n ℓ a : ℕ}

/-! ### Walks with one more step -/

/-- The vertices of a walk are smaller than `r`. -/
theorem Walk.vertex_lt (c : Walk r adm n ℓ) {j : ℕ} (hj : j ≤ n) : c.vertex j < r := by
  rw [c.vertex_of_lt (by omega)]
  exact (c.1 _).isLt

/-- The last step of a walk is an edge. -/
theorem Walk.adm_last (c : Walk r adm (n + 1) ℓ) : adm (c.vertex n) ℓ := by
  have h := c.adm_vertex (j := n) (by omega)
  rwa [c.vertex_last] at h

/-- The walk with the vertices `f 0, …, f n`. -/
def Walk.ofFun (f : ℕ → ℕ) (h0 : f 0 = 1) (hn : f n = ℓ) (hlt : ∀ j, j ≤ n → f j < r)
    (hadm : ∀ j, j < n → adm (f j) (f (j + 1))) : Walk r adm n ℓ :=
  ⟨fun j => ⟨f j, hlt j (by omega)⟩, h0, hn, fun j => hadm j j.isLt⟩

/-- The vertices of the walk with the vertices `f 0, …, f n`. -/
theorem Walk.vertex_ofFun {f : ℕ → ℕ} (h0 : f 0 = 1) (hn : f n = ℓ)
    (hlt : ∀ j, j ≤ n → f j < r) (hadm : ∀ j, j < n → adm (f j) (f (j + 1))) {j : ℕ}
    (hj : j ≤ n) : (Walk.ofFun f h0 hn hlt hadm).vertex j = f j := by
  rw [Walk.vertex_of_lt _ (by omega)]
  rfl

/-- A walk to `a` followed by a step from `a` to `ℓ`. -/
def Walk.snoc (c : Walk r adm n a) (hℓ : ℓ < r) (h : adm a ℓ) : Walk r adm (n + 1) ℓ :=
  Walk.ofFun (fun j => if j ≤ n then c.vertex j else ℓ) (by simp [c.vertex_zero]) (by simp)
    (fun j _ => by
      by_cases hjn : j ≤ n
      · rw [if_pos hjn]
        exact c.vertex_lt hjn
      · rw [if_neg hjn]
        exact hℓ)
    (fun j hj => by
      by_cases hjn : j + 1 ≤ n
      · rw [if_pos (by omega), if_pos hjn]
        exact c.adm_vertex (by omega)
      · obtain rfl : j = n := by omega
        rw [if_pos le_rfl, if_neg (by omega), c.vertex_last]
        exact h)

/-- The first vertices of a walk with one more step are those of the walk. -/
theorem Walk.vertex_snoc_of_le (c : Walk r adm n a) (hℓ : ℓ < r) (h : adm a ℓ) {j : ℕ}
    (hj : j ≤ n) : (c.snoc hℓ h).vertex j = c.vertex j := by
  rw [Walk.snoc, Walk.vertex_ofFun _ _ _ _ (by omega), if_pos hj]

/-- A walk to `a` followed by one more step passes through `a` before the last step. -/
theorem Walk.vertex_snoc_self (c : Walk r adm n a) (hℓ : ℓ < r) (h : adm a ℓ) :
    (c.snoc hℓ h).vertex n = a := by
  rw [c.vertex_snoc_of_le hℓ h le_rfl, c.vertex_last]

/-- A walk without its last step, which ends at the vertex `a` that the walk visits before its
last step. -/
def Walk.init (c : Walk r adm (n + 1) ℓ) (a : ℕ) (ha : c.vertex n = a) : Walk r adm n a :=
  Walk.ofFun c.vertex c.vertex_zero ha (fun _ hj => c.vertex_lt (by omega)) fun _ hj =>
    c.adm_vertex (by omega)

/-- The vertices of a walk without its last step. -/
theorem Walk.vertex_init (c : Walk r adm (n + 1) ℓ) (a : ℕ) (ha : c.vertex n = a) {j : ℕ}
    (hj : j ≤ n) : (c.init a ha).vertex j = c.vertex j :=
  Walk.vertex_ofFun _ _ _ _ hj

/-- Removing the last step of a walk and adding it again gives the walk back. -/
theorem Walk.snoc_init (c : Walk r adm (n + 1) ℓ) (a : ℕ) (ha : c.vertex n = a) (hℓ : ℓ < r)
    (h : adm a ℓ) : (c.init a ha).snoc hℓ h = c :=
  Walk.ext_vertex fun j hj => by
    by_cases hjn : j ≤ n
    · rw [Walk.vertex_snoc_of_le _ _ _ hjn, Walk.vertex_init _ _ _ hjn]
    · obtain rfl : j = n + 1 := by omega
      rw [Walk.vertex_last, Walk.vertex_last]

/-- Adding a step to a walk and removing it again gives the walk back. -/
theorem Walk.init_snoc (c : Walk r adm n a) (hℓ : ℓ < r) (h : adm a ℓ) :
    (c.snoc hℓ h).init a (c.vertex_snoc_self hℓ h) = c :=
  Walk.ext_vertex fun j hj => by
    rw [Walk.vertex_init _ _ _ (by omega), c.vertex_snoc_of_le hℓ h (by omega)]

/-- Two walks agree away from the position `k + 1`, in the sense used by the generators, if
and only if their vertices agree there. -/
theorem Walk.forall_ne_iff (p q : Walk r adm n ℓ) (k : ℕ) :
    (∀ j : Fin (n + 1), (j : ℕ) ≠ k + 1 → p.1 j = q.1 j) ↔
      ∀ j, j ≤ n → j ≠ k + 1 → p.vertex j = q.vertex j := by
  constructor
  · intro h j hj hjk
    rw [p.vertex_of_lt (by omega), q.vertex_of_lt (by omega), h ⟨j, by omega⟩ hjk]
  · intro h j hjk
    apply Fin.ext
    have := h j (by have := j.isLt; omega) hjk
    rwa [p.vertex_of_lt j.isLt, q.vertex_of_lt j.isLt] at this

variable (r adm n) in
/-- The walks of `n + 1` steps to `ℓ` are the walks of `n` steps to a vertex `a` with an edge
to `ℓ`, followed by the step from `a` to `ℓ`. -/
def walkSuccEquiv (hℓ : ℓ < r) :
    Walk r adm (n + 1) ℓ ≃ Σ a : {a : Fin r // adm a ℓ}, Walk r adm n (a : Fin r) where
  toFun P := ⟨⟨⟨P.vertex n, P.vertex_lt (Nat.le_succ n)⟩, P.adm_last⟩, P.init _ rfl⟩
  invFun x := x.2.snoc hℓ x.1.2
  left_inv P := P.snoc_init _ rfl hℓ P.adm_last
  right_inv := by
    rintro ⟨⟨⟨a, har⟩, ha⟩, c⟩
    have key : ∀ (P : Walk r adm (n + 1) ℓ) (hP : P.vertex n = a),
        (⟨⟨⟨P.vertex n, P.vertex_lt (Nat.le_succ n)⟩, P.adm_last⟩, P.init _ rfl⟩ :
          Σ a : {a : Fin r // adm a ℓ}, Walk r adm n (a : Fin r)) =
        ⟨⟨⟨a, har⟩, ha⟩, P.init a hP⟩ := by
      intro P hP
      subst hP
      rfl
    exact (key _ (Walk.vertex_snoc_self c hℓ ha)).trans
      (congrArg (Sigma.mk (⟨⟨a, har⟩, ha⟩ : {a : Fin r // adm a ℓ})) (Walk.init_snoc c hℓ ha))

/-- The decomposition of a walk that passes through `a` before its last step. -/
theorem walkSuccEquiv_apply (hℓ : ℓ < r) (P : Walk r adm (n + 1) ℓ) (a : Fin r)
    (ha : adm a ℓ) (hP : P.vertex n = a) :
    walkSuccEquiv r adm n hℓ P = ⟨⟨a, ha⟩, P.init a hP⟩ := by
  obtain ⟨a, har⟩ := a
  have hP' : P.vertex n = a := hP
  subst hP'
  rfl

/-! ### Counting walks -/

variable [DecidableRel adm]

/-- There is exactly one walk without steps, to the vertex `1`. -/
theorem card_walk_zero (ℓ : Fin r) :
    Fintype.card (Walk r adm 0 ℓ) = if (ℓ : ℕ) = 1 then 1 else 0 := by
  by_cases h : (ℓ : ℕ) = 1
  · rw [if_pos h, Fintype.card_eq_one_iff]
    refine ⟨Walk.ofFun (fun _ => 1) rfl h.symm (fun _ _ => h ▸ ℓ.2)
      (fun j hj => absurd hj (Nat.not_lt_zero j)), fun c => ?_⟩
    exact Walk.ext_vertex fun j hj => by
      obtain rfl : j = 0 := by omega
      rw [c.vertex_zero, Walk.vertex_zero]
  · rw [if_neg h, Fintype.card_eq_zero_iff]
    exact ⟨fun c => h (by rw [← c.vertex_last, c.vertex_zero])⟩

/-- The number of walks of `n + 1` steps to `ℓ` is the sum of the numbers of walks of `n` steps
to the vertices with an edge to `ℓ`. -/
theorem card_walk_succ (ℓ : Fin r) :
    Fintype.card (Walk r adm (n + 1) ℓ) =
      ∑ a : Fin r, if adm a ℓ then Fintype.card (Walk r adm n a) else 0 := by
  rw [Fintype.card_congr (walkSuccEquiv r adm n ℓ.2), Fintype.card_sigma, ← Finset.sum_filter,
    ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]

/-! ### The block diagonal embedding -/

/-- The action on walks of `n + 1` steps of a family of matrices on walks of `n` steps, acting
on the first `n` steps: on the walks to `ℓ` it is the block diagonal matrix of the components at
the vertices `a` with an edge to `ℓ`, in the decomposition of the walks by the vertex before
their last step. -/
noncomputable def succ (M : Alg r adm n) : Alg r adm (n + 1) := fun ℓ =>
  (Matrix.blockDiagonal' fun a : {a : Fin r // adm a ℓ} => M a.1).submatrix
    (walkSuccEquiv r adm n ℓ.2) (walkSuccEquiv r adm n ℓ.2)

omit [DecidableRel adm] in
/-- The entries of `succ M` between two walks through the same vertex before their last
step. -/
theorem succ_apply_of_eq (M : Alg r adm n) (ℓ : Fin r) (P Q : Walk r adm (n + 1) ℓ) (a : Fin r)
    (hP : P.vertex n = a) (hQ : Q.vertex n = a) :
    succ M ℓ P Q = M a (P.init a hP) (Q.init a hQ) := by
  have ha : adm a ℓ := hP ▸ P.adm_last
  unfold succ
  rw [Matrix.submatrix_apply, walkSuccEquiv_apply ℓ.2 P a ha hP,
    walkSuccEquiv_apply ℓ.2 Q a ha hQ, Matrix.blockDiagonal'_apply_eq]

omit [DecidableRel adm] in
/-- The entries of `succ M` between two walks through different vertices before their last
step vanish. -/
theorem succ_apply_of_ne (M : Alg r adm n) (ℓ : Fin r) (P Q : Walk r adm (n + 1) ℓ)
    (h : P.vertex n ≠ Q.vertex n) : succ M ℓ P Q = 0 := by
  unfold succ
  rw [Matrix.submatrix_apply,
    walkSuccEquiv_apply ℓ.2 P ⟨P.vertex n, P.vertex_lt (Nat.le_succ n)⟩ P.adm_last rfl,
    walkSuccEquiv_apply ℓ.2 Q ⟨Q.vertex n, Q.vertex_lt (Nat.le_succ n)⟩ Q.adm_last rfl,
    Matrix.blockDiagonal'_apply_ne]
  intro e
  exact h (congrArg (fun x : {a : Fin r // adm a ℓ} => ((x : Fin r) : ℕ)) e)

omit [DecidableRel adm] in
/-- The entries of `succ M` between two walks obtained by adding the same step. -/
theorem succ_apply_snoc (M : Alg r adm n) (ℓ : Fin r) (a : Fin r) (ha : adm a ℓ)
    (c c' : Walk r adm n a) : succ M ℓ (c.snoc ℓ.2 ha) (c'.snoc ℓ.2 ha) = M a c c' := by
  rw [succ_apply_of_eq M ℓ _ _ a (c.vertex_snoc_self ℓ.2 ha) (c'.vertex_snoc_self ℓ.2 ha),
    Walk.init_snoc, Walk.init_snoc]

omit [DecidableRel adm] in
/-- `succ` preserves the unit. -/
theorem succ_one : succ (1 : Alg r adm n) = 1 := by
  funext ℓ
  unfold succ
  rw [show (fun a : {a : Fin r // adm a ℓ} => (1 : Alg r adm n) a.1) = 1 from rfl,
    Matrix.blockDiagonal'_one, Matrix.submatrix_one_equiv]
  rfl

/-- `succ` preserves products. -/
theorem succ_mul (M N : Alg r adm n) : succ (M * N) = succ M * succ N := by
  funext ℓ
  rw [Pi.mul_apply]
  unfold succ
  rw [Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal'_mul]
  rfl

omit [DecidableRel adm] in
/-- `succ` preserves sums. -/
theorem succ_add (M N : Alg r adm n) : succ (M + N) = succ M + succ N := by
  funext ℓ
  rw [Pi.add_apply]
  unfold succ
  rw [show (fun a : {a : Fin r // adm a ℓ} => (M + N) a.1) =
      (fun a : {a : Fin r // adm a ℓ} => M a.1) +
        fun a : {a : Fin r // adm a ℓ} => N a.1 from rfl,
    Matrix.blockDiagonal'_add]
  rfl

omit [DecidableRel adm] in
/-- `succ` preserves scalar multiples. -/
theorem succ_smul (c : ℂ) (M : Alg r adm n) : succ (c • M) = c • succ M := by
  funext ℓ
  rw [Pi.smul_apply]
  unfold succ
  rw [show (fun a : {a : Fin r // adm a ℓ} => (c • M) a.1) =
      c • fun a : {a : Fin r // adm a ℓ} => M a.1 from rfl,
    Matrix.blockDiagonal'_smul]
  rfl

omit [DecidableRel adm] in
/-- `succ` preserves zero. -/
theorem succ_zero : succ (0 : Alg r adm n) = 0 := by
  have h := succ_smul (0 : ℂ) (0 : Alg r adm n)
  rwa [zero_smul, zero_smul] at h

omit [DecidableRel adm] in
/-- `succ` preserves negatives. -/
theorem succ_neg (M : Alg r adm n) : succ (-M) = -succ M := by
  have h := succ_smul (-1 : ℂ) M
  rwa [neg_one_smul, neg_one_smul] at h

omit [DecidableRel adm] in
/-- `succ` preserves adjoints. -/
theorem succ_star (M : Alg r adm n) : succ (star M) = star (succ M) := by
  funext ℓ
  rw [Pi.star_apply]
  unfold succ
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
    Matrix.blockDiagonal'_conjTranspose]
  rfl

variable (r adm n) in
/-- `succ` as a homomorphism of algebras. -/
noncomputable def succHom : Alg r adm n →ₐ[ℂ] Alg r adm (n + 1) where
  toFun := succ
  map_one' := succ_one
  map_mul' := succ_mul
  map_zero' := succ_zero
  map_add' := succ_add
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, succ_smul, succ_one]

omit [DecidableRel adm] in
/-- `succ` is continuous. -/
theorem continuous_succ : Continuous (succ : Alg r adm n → Alg r adm (n + 1)) := by
  refine continuous_pi fun ℓ => ?_
  unfold succ
  exact Continuous.matrix_submatrix
    (Continuous.matrix_blockDiagonal' (continuous_pi fun a => continuous_apply a.1)) _ _

/-- The trace of `succ M` on the walks to `ℓ` is the sum of the traces of the components of `M`
at the vertices with an edge to `ℓ`. -/
theorem trace_succ (M : Alg r adm n) (ℓ : Fin r) :
    (succ M ℓ).trace = ∑ a : {a : Fin r // adm a ℓ}, (M a.1).trace := by
  unfold succ Matrix.trace
  simp only [Matrix.diag_apply, Matrix.submatrix_apply]
  rw [Equiv.sum_comp (walkSuccEquiv r adm n ℓ.2)
    (fun x => Matrix.blockDiagonal' (fun a : {a : Fin r // adm a ℓ} => M a.1) x x),
    Fintype.sum_sigma]
  simp only [Matrix.blockDiagonal'_apply_eq]

omit [DecidableRel adm] in
/-- A skew-Hermitian family stays skew-Hermitian when it acts on the first `n` steps of the
walks of `n + 1` steps. -/
theorem conjTranspose_succ {M : Alg r adm n} (hM : star M = -M) (ℓ : Fin r) :
    (succ M ℓ).conjTranspose = -succ M ℓ := by
  have h := congrFun (succ_star M) ℓ
  rw [hM, succ_neg] at h
  exact h.symm

/-! ### Generators, closure and Lie algebra -/

variable {B : ℕ → ℕ → ℕ → ℕ → ℂ}

omit [DecidableRel adm] in
/-- A generator that does not involve the last step, acting on the first `n` steps of the walks
of `n + 1` steps, is the generator with the same index for `n + 1` steps. -/
theorem succ_braid {k : ℕ} (hk : k + 2 ≤ n) :
    succ (braid r adm B n k) = braid r adm B (n + 1) k := by
  funext ℓ
  ext P Q
  show succ (braid r adm B n k) ℓ P Q = gen r adm B (n + 1) ℓ k P Q
  by_cases hPQ : P.vertex n = Q.vertex n
  · rw [succ_apply_of_eq _ ℓ P Q ⟨Q.vertex n, Q.vertex_lt (Nat.le_succ n)⟩ hPQ rfl]
    show gen r adm B n _ k _ _ = _
    rw [gen_apply, gen_apply]
    simp only [Walk.forall_ne_iff]
    have hiff : (∀ j, j ≤ n → j ≠ k + 1 →
          (P.init (Q.vertex n) hPQ).vertex j = (Q.init (Q.vertex n) rfl).vertex j) ↔
        ∀ j, j ≤ n + 1 → j ≠ k + 1 → P.vertex j = Q.vertex j := by
      constructor
      · intro h j hj hjk
        by_cases hjn : j ≤ n
        · have := h j hjn hjk
          rwa [Walk.vertex_init _ _ _ hjn, Walk.vertex_init _ _ _ hjn] at this
        · obtain rfl : j = n + 1 := by omega
          rw [P.vertex_last, Q.vertex_last]
      · intro h j hj hjk
        rw [Walk.vertex_init _ _ _ hj, Walk.vertex_init _ _ _ hj]
        exact h j (by omega) hjk
    rw [Walk.vertex_init _ _ _ (by omega : k ≤ n), Walk.vertex_init _ _ _ (by omega : k + 2 ≤ n),
      Walk.vertex_init _ _ _ (by omega : k + 1 ≤ n), Walk.vertex_init _ _ _ (by omega : k + 1 ≤ n)]
    exact if_congr hiff rfl rfl
  · rw [succ_apply_of_ne _ ℓ P Q hPQ, gen_apply, if_neg]
    intro h
    exact hPQ (((Walk.forall_ne_iff P Q k).1 h) n (by omega) (by omega))

/-- Acting on the first `n` steps maps the closure of a face model for `n` steps into the
closure for `n + 1` steps. -/
theorem succ_mem_closure {M : Alg r adm n} (hM : M ∈ closure r adm B n) :
    succ M ∈ closure r adm B (n + 1) := by
  have hle : closure r adm B n ≤
      (closure r adm B (n + 1)).comap (succHom r adm n : Alg r adm n →* Alg r adm (n + 1)) := by
    refine Submonoid.topologicalClosure_minimal _ ?_ ?_
    · rw [Submonoid.closure_le]
      rintro _ (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
      · show succ (braid r adm B n k) ∈ closure r adm B (n + 1)
        rw [succ_braid hk]
        exact braid_mem (Nat.le_succ_of_le hk)
      · show succ (star (braid r adm B n k)) ∈ closure r adm B (n + 1)
        rw [succ_star, succ_braid hk]
        exact star_braid_mem (Nat.le_succ_of_le hk)
    · exact isClosed_closure.preimage continuous_succ
  exact hle hM

/-- Acting on the first `n` steps maps the Lie algebra of a face model for `n` steps into the
Lie algebra for `n + 1` steps. -/
theorem succ_mem_lie {X : Alg r adm n} (hX : X ∈ lie r adm B n) :
    succ X ∈ lie r adm B (n + 1) := by
  let +nondep : NormedAlgebra ℚ (Alg r adm n) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (Alg r adm (n + 1)) := .restrictScalars ℚ ℂ _
  intro t
  have h1 := succ_mem_closure (hX t)
  have h2 : succ (exp (t • X)) = exp (t • succ X) := by
    have h3 := map_exp (succHom r adm n) continuous_succ (t • X)
    have h4 : (succHom r adm n) (t • X) = t • succ X := by
      show succ (t • X) = t • succ X
      rw [← Complex.coe_smul, succ_smul, Complex.coe_smul]
    rw [h4] at h3
    exact h3
  rwa [h2] at h1

/-! ### Families concentrated in one sector -/

omit [DecidableRel adm] in
/-- The image of a family concentrated in the sector `a`: on the walks to `ℓ` it is the given
matrix on the walks that pass through `a` before their last step, and zero elsewhere. -/
theorem succ_single_apply (a : Fin r) (X : Matrix (Walk r adm n a) (Walk r adm n a) ℂ)
    (ℓ : Fin r) (P Q : Walk r adm (n + 1) ℓ) :
    succ (Pi.single a X : Alg r adm n) ℓ P Q =
      if h : P.vertex n = a ∧ Q.vertex n = a then X (P.init a h.1) (Q.init a h.2) else 0 := by
  by_cases hPQ : P.vertex n = Q.vertex n
  · by_cases hQ : Q.vertex n = a
    · rw [dif_pos ⟨hPQ.trans hQ, hQ⟩, succ_apply_of_eq _ ℓ P Q a (hPQ.trans hQ) hQ,
        Pi.single_eq_same]
    · rw [dif_neg (fun h => hQ h.2),
        succ_apply_of_eq _ ℓ P Q ⟨Q.vertex n, Q.vertex_lt (Nat.le_succ n)⟩ hPQ rfl]
      have hne : (⟨Q.vertex n, Q.vertex_lt (Nat.le_succ n)⟩ : Fin r) ≠ a := fun e =>
        hQ (congrArg Fin.val e)
      rw [Pi.single_eq_of_ne hne]
      rfl
  · rw [succ_apply_of_ne _ ℓ P Q hPQ, dif_neg]
    rintro ⟨h1, h2⟩
    exact hPQ (h1.trans h2.symm)

omit [DecidableRel adm] in
/-- The image of a family concentrated in the sector `a` vanishes on the walks to a vertex `ℓ`
without an edge from `a`. -/
theorem succ_single_eq_zero (a : Fin r) (X : Matrix (Walk r adm n a) (Walk r adm n a) ℂ)
    (ℓ : Fin r) (h : ¬ adm a ℓ) : succ (Pi.single a X : Alg r adm n) ℓ = 0 := by
  ext P Q
  rw [succ_single_apply, dif_neg, Matrix.zero_apply]
  rintro ⟨h1, -⟩
  exact h (h1 ▸ P.adm_last)

/-- The trace of the image of a family concentrated in the sector `a`, on the walks to a
vertex `ℓ` with an edge from `a`. -/
theorem trace_succ_single (a : Fin r) (X : Matrix (Walk r adm n a) (Walk r adm n a) ℂ)
    (ℓ : Fin r) (h : adm a ℓ) : (succ (Pi.single a X : Alg r adm n) ℓ).trace = X.trace := by
  rw [trace_succ, Finset.sum_eq_single (⟨a, h⟩ : {a : Fin r // adm a ℓ})]
  · rw [Pi.single_eq_same]
  · intro b _ hb
    have hne : (b : Fin r) ≠ a := fun e => hb (Subtype.ext e)
    rw [Pi.single_eq_of_ne hne]
    exact Matrix.trace_zero _ _
  · intro h'
    exact absurd (Finset.mem_univ _) h'

/-- Every matrix on the walks to `ℓ` whose entries vanish off the walks that pass through `a`
before their last step is the image of a family concentrated in the sector `a`; the matrix of
the family has the same trace, and is skew-Hermitian if the given matrix is. -/
theorem exists_succ_single_eq (a ℓ : Fin r) (h : adm a ℓ)
    (Z : Matrix (Walk r adm (n + 1) ℓ) (Walk r adm (n + 1) ℓ) ℂ)
    (hZ : ∀ P Q, Z P Q ≠ 0 → P.vertex n = a ∧ Q.vertex n = a) :
    ∃ X : Matrix (Walk r adm n a) (Walk r adm n a) ℂ,
      succ (Pi.single a X : Alg r adm n) ℓ = Z ∧ X.trace = Z.trace ∧
        (Z.conjTranspose = -Z → X.conjTranspose = -X) := by
  let X : Matrix (Walk r adm n a) (Walk r adm n a) ℂ :=
    fun c c' => Z (c.snoc ℓ.2 h) (c'.snoc ℓ.2 h)
  have hX : succ (Pi.single a X : Alg r adm n) ℓ = Z := by
    ext P Q
    rw [succ_single_apply]
    by_cases hPQ : P.vertex n = a ∧ Q.vertex n = a
    · rw [dif_pos hPQ]
      show Z ((P.init a hPQ.1).snoc ℓ.2 h) ((Q.init a hPQ.2).snoc ℓ.2 h) = Z P Q
      rw [Walk.snoc_init, Walk.snoc_init]
    · rw [dif_neg hPQ]
      by_contra h0
      exact hPQ (hZ P Q (Ne.symm h0))
  refine ⟨X, hX, ?_, fun hs => ?_⟩
  · rw [← hX, trace_succ_single a X ℓ h]
  · ext c c'
    have := congrFun (congrFun hs (c.snoc ℓ.2 h)) (c'.snoc ℓ.2 h)
    rw [Matrix.conjTranspose_apply, Matrix.neg_apply] at this
    rw [Matrix.conjTranspose_apply, Matrix.neg_apply]
    exact this

end JonesRep.Face
