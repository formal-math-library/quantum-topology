import Canon.Lemmas.LieSuper.Ladder.Functional
import Canon.Lemmas.LieSuper.Ladder.Schur
import Canon.Lemmas.LieSuper.Ladder.TableForm
import Canon.Lemmas.LieSuper.PlaneForm

/-!
# The table of structure constants of a Lie superalgebra `sl(2) ⊕ K ⊕ (k² ⊗ V)`

The Lie superalgebra `LieSuperalgebraB.planeExtension`, with even part `sl(2) × K` and odd part
`k² ⊗ V`, has a homogeneous basis made of the vectors `e`, `f`, `h` of `sl(2)`, a basis of the
Lie algebra `K` and two copies of a basis of `V`.  This file gives its brackets as integer
combinations of the basis, from three small tables: the brackets in `K`, the action of `K` on
`V` and the pairing of `V` with values in `K`; and the vectors dual to the basis for a form
`α tr(A A') + β κ(X, X') + δ' (B(s₁, t₂) - B(s₂, t₁))`.  These are the tables that the list
programs of `Canon.Lemmas.LieSuper.Ladder.Table` run on.

## Main definitions

* `LieSuperalgebraB.PlaneTable.planeBasis`: the homogeneous basis, indexed by
  `Fin (3 + a + (d + d))`.
* `LieSuperalgebraB.PlaneTable.planeTable`: the table of its brackets.
* `LieSuperalgebraB.PlaneTable.planeDual`: the lists of coefficients of its dual vectors.

## Main results

* `LieSuperalgebraB.PlaneTable.bracket_planeBasis`: the brackets of the basis.
* `LieSuperalgebraB.PlaneTable.coord_ladderOp_planeBasis`: the ladder operators from the tables.
* `LieSuperalgebraB.PlaneTable.supertrace_planeBasis`: the Killing form from the tables.
* `LieSuperalgebraB.PlaneTable.exists_hasLadderValue_planeExtension`: the Killing constant and
  a ladder value of a simple `sl(2) ⊕ K ⊕ (k² ⊗ V)` from one run of the list program.
-/

open Matrix LieAlgebra.SpecialLinear

namespace LieSuperalgebraB

namespace PlaneTable

open LadderTable

/-! ### The basis of `sl(2)` -/

section Sl

attribute [local instance] LieRing.ofAssociativeRing

variable (F : Type*) [Field F]

/-- The vectors `e`, `f`, `h` of `sl(2)` at the indices `0`, `1`, `2`, and zero at the other
indices. -/
def slVec : ℕ → sl (Fin 2) F
  | 0 => single 0 1 (by decide) 1
  | 1 => single 1 0 (by decide) 1
  | 2 => singleSubSingle 0 1 1
  | _ => 0

/-- The matrix of `e`. -/
theorem slVec_zero : (slVec F 0 : Matrix (Fin 2) (Fin 2) F) = !![0, 1; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slVec]

/-- The matrix of `f`. -/
theorem slVec_one : (slVec F 1 : Matrix (Fin 2) (Fin 2) F) = !![0, 0; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slVec]

/-- The matrix of `h`. -/
theorem slVec_two : (slVec F 2 : Matrix (Fin 2) (Fin 2) F) = !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slVec]

/-- The table of the brackets of `e`, `f`, `h`. -/
def slTable : ℕ → ℕ → List (ℕ × ℤ)
  | 0, 1 => [(2, 1)]
  | 1, 0 => [(2, -1)]
  | 2, 0 => [(0, 2)]
  | 0, 2 => [(0, -2)]
  | 2, 1 => [(1, -2)]
  | 1, 2 => [(1, 2)]
  | _, _ => []

/-- The matrix of a combination of elements of `sl(2)`. -/
theorem coe_comb_sl (y : ℕ → sl (Fin 2) F) (s : List (ℕ × ℤ)) :
    ((comb y s : sl (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      comb (fun i => (y i : Matrix (Fin 2) (Fin 2) F)) s :=
  map_comb (sl (Fin 2) F).toSubmodule.subtype.toAddMonoidHom y s

/-- The brackets of `e`, `f`, `h`. -/
theorem slVec_lie (i j : ℕ) (hi : i < 3) (hj : j < 3) :
    ⁅slVec F i, slVec F j⁆ = comb (slVec F) (slTable i j) := by
  refine Subtype.ext ?_
  rw [coe_comb_sl, sl_bracket]
  interval_cases i <;> interval_cases j <;>
    simp only [slTable, comb_cons, comb_nil, slVec_zero, slVec_one, slVec_two, add_zero] <;>
    ext a b <;> fin_cases a <;> fin_cases b <;> (simp <;> norm_num)

end Sl

/-! ### The brackets in blocks -/

/-- The four kinds of basis vectors of `sl(2) ⊕ K ⊕ (k² ⊗ V)`, with their place in their block:
the vectors of `sl(2)`, those of `K`, and those of the two copies of `V`. -/
inductive Blk where
  /-- The `i`-th vector of `sl(2)`. -/
  | sl (i : ℕ)
  /-- The `k`-th basis vector of the Lie algebra `K`. -/
  | alg (k : ℕ)
  /-- The `m`-th basis vector of `V` in the first copy. -/
  | up (m : ℕ)
  /-- The `m`-th basis vector of `V` in the second copy. -/
  | dn (m : ℕ)
  deriving DecidableEq

/-- A list of coefficients of places in a block, as a list of coefficients of basis vectors. -/
def emb (f : ℕ → Blk) (s : List (ℕ × ℤ)) : List (Blk × ℤ) :=
  s.map fun e => (f e.1, e.2)

/-- A list of coefficients with the opposite coefficients. -/
def negl {ι : Type*} (s : List (ι × ℤ)) : List (ι × ℤ) :=
  s.map fun e => (e.1, -e.2)

/-- The combination of a list with the opposite coefficients. -/
theorem comb_negl {ι N : Type*} [AddCommGroup N] (x : ι → N) (s : List (ι × ℤ)) :
    comb x (negl s) = -comb x s := by
  have h := comb_map_mul x (-1) s
  simpa [negl] using h

/-- The table of the brackets of the basis vectors of `sl(2) ⊕ K ⊕ (k² ⊗ V)`, from the table
`cK` of the brackets in `K`, the table `R` of the action of `K` on `V`, the table `Ph` of the
pairing of `V` with values in `K` and the constant `c₀`. -/
def blkTable (cK R Ph : ℕ → ℕ → List (ℕ × ℤ)) (c₀ : ℤ) : Blk → Blk → List (Blk × ℤ)
  | .sl i, .sl j => emb .sl (slTable i j)
  | .sl _, .alg _ => []
  | .sl i, .up m => match i with
    | 1 => [(.dn m, 1)]
    | 2 => [(.up m, 1)]
    | _ => []
  | .sl i, .dn m => match i with
    | 0 => [(.up m, 1)]
    | 2 => [(.dn m, -1)]
    | _ => []
  | .alg _, .sl _ => []
  | .alg k, .alg l => emb .alg (cK k l)
  | .alg k, .up m => emb .up (R k m)
  | .alg k, .dn m => emb .dn (R k m)
  | .up m, .sl i => match i with
    | 1 => [(.dn m, -1)]
    | 2 => [(.up m, -1)]
    | _ => []
  | .up m, .alg k => negl (emb .up (R k m))
  | .up m, .up m' => if m = m' then [(.sl 0, 2 * c₀)] else []
  | .up m, .dn m' => (if m = m' then [(.sl 2, -c₀)] else []) ++ emb .alg (Ph m m')
  | .dn m, .sl i => match i with
    | 0 => [(.up m, -1)]
    | 2 => [(.dn m, 1)]
    | _ => []
  | .dn m, .alg k => negl (emb .dn (R k m))
  | .dn m, .up m' => (if m = m' then [(.sl 2, -c₀)] else []) ++ negl (emb .alg (Ph m m'))
  | .dn m, .dn m' => if m = m' then [(.sl 1, -(2 * c₀))] else []

section Bracket

attribute [local instance] LieRing.ofAssociativeRing

variable {F : Type*} [Field F] {K V : Type*} [LieRing K] [LieAlgebra F K] [AddCommGroup V]
  [Module F V] {ρ : K →ₗ[F] V →ₗ[F] V} {B : V →ₗ[F] V →ₗ[F] F} {Φ : V →ₗ[F] V →ₗ[F] K} {c : F}
  {a d : ℕ}

/-- The basis vectors of `sl(2) ⊕ K ⊕ (k² ⊗ V)` by blocks, from a family `bK` in `K` and a
family `bV` in `V`; zero outside the range of the families. -/
def blkVec (bK : Fin a → K) (bV : Fin d → V) : Blk → (sl (Fin 2) F × K) × (V × V)
  | .sl i => ((slVec F i, 0), 0)
  | .alg k => ((0, extend bK k), 0)
  | .up m => (0, (extend bV m, 0))
  | .dn m => (0, (0, extend bV m))

/-- The indices of a block that stand for a basis vector. -/
def valid (a d : ℕ) : Blk → Bool
  | .sl i => decide (i < 3)
  | .alg k => decide (k < a)
  | .up m => decide (m < d)
  | .dn m => decide (m < d)

variable (bK : Fin a → K) (bV : Fin d → V)

omit [LieAlgebra F K] [Module F V] in
/-- A combination of the vectors of `sl(2)` among the basis vectors. -/
theorem comb_emb_sl (s : List (ℕ × ℤ)) :
    comb (blkVec (F := F) bK bV) (emb .sl s) = ((comb (slVec F) s, 0), 0) := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    rw [emb, List.map_cons, comb_cons, comb_cons]
    rw [emb] at ih
    rw [ih]
    simp [blkVec]

omit [LieAlgebra F K] [Module F V] in
/-- A combination of the vectors of `K` among the basis vectors. -/
theorem comb_emb_alg (s : List (ℕ × ℤ)) :
    comb (blkVec (F := F) bK bV) (emb .alg s) = ((0, comb (extend bK) s), 0) := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    rw [emb, List.map_cons, comb_cons, comb_cons]
    rw [emb] at ih
    rw [ih]
    simp [blkVec]

omit [LieAlgebra F K] [Module F V] in
/-- A combination of the vectors of the first copy of `V` among the basis vectors. -/
theorem comb_emb_up (s : List (ℕ × ℤ)) :
    comb (blkVec (F := F) bK bV) (emb .up s) = (0, (comb (extend bV) s, 0)) := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    rw [emb, List.map_cons, comb_cons, comb_cons]
    rw [emb] at ih
    rw [ih]
    simp [blkVec]

omit [LieAlgebra F K] [Module F V] in
/-- A combination of the vectors of the second copy of `V` among the basis vectors. -/
theorem comb_emb_dn (s : List (ℕ × ℤ)) :
    comb (blkVec (F := F) bK bV) (emb .dn s) = (0, (0, comb (extend bV) s)) := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    rw [emb, List.map_cons, comb_cons, comb_cons]
    rw [emb] at ih
    rw [ih]
    simp [blkVec]


variable (hρ : ∀ X Y v, ρ ⁅X, Y⁆ v = ρ X (ρ Y v) - ρ Y (ρ X v))
  (hBs : ∀ s t, B s t = B t s) (hBρ : ∀ X s t, B (ρ X s) t + B s (ρ X t) = 0)
  (hΦa : ∀ s t, Φ s t = -Φ t s)
  (hΦρ : ∀ X s t, ⁅X, Φ s t⁆ = Φ (ρ X s) t + Φ s (ρ X t))
  (hF : ∀ s t u, ρ (Φ t u) s + ρ (Φ s u) t = c • (B t u • s + B s u • t - (2 * B s t) • u))

/-- The bracket of `sl(2) ⊕ K ⊕ (k² ⊗ V)`. -/
theorem bracket_eq (x y : (sl (Fin 2) F × K) × (V × V)) :
    (planeExtension hρ hBs hBρ hΦa hΦρ hF).bracket x y =
      (⁅x.1, y.1⁆ + planePair B Φ c x.2 y.2, planeAct ρ x.1 y.2 - planeAct ρ y.1 x.2) :=
  rfl

/-- The `sl(2)`-valued pairing in terms of `e`, `f`, `h`. -/
theorem planeMoment_eq (T T' : V × V) :
    planeMoment B T T' = (2 * B T.1 T'.1) • slVec F 0 - (2 * B T.2 T'.2) • slVec F 1 -
      (B T.1 T'.2 + B T.2 T'.1) • slVec F 2 := by
  refine Subtype.ext ?_
  rw [planeMoment_apply]
  simp only [AddSubgroupClass.coe_sub, SetLike.val_smul, slVec_zero, slVec_one, slVec_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The combination of a single vector. -/
theorem comb_single {ι N : Type*} [AddCommGroup N] (x : ι → N) (i : ι) (z : ℤ) :
    comb x [(i, z)] = z • x i := by
  rw [comb_cons, comb_nil, add_zero]

variable (cK R Ph : ℕ → ℕ → List (ℕ × ℤ)) (c₀ : ℤ)

include hρ hBs hBρ hΦa hΦρ hF in
/-- The brackets of the basis vectors of `sl(2) ⊕ K ⊕ (k² ⊗ V)` are the combinations given by
the table `blkTable`, when the tables `cK`, `R`, `Ph` give the brackets in `K`, the action of
`K` on `V` and the pairing with values in `K`, and the basis of `V` is orthonormal. -/
theorem bracket_blkVec (hc : (c₀ : F) = c)
    (hcK : ∀ k l : Fin a, ⁅bK k, bK l⁆ = comb (extend bK) (cK k l))
    (hR : ∀ (k : Fin a) (m : Fin d), ρ (bK k) (bV m) = comb (extend bV) (R k m))
    (hPh : ∀ m m' : Fin d, Φ (bV m) (bV m') = comb (extend bK) (Ph m m'))
    (hBo : ∀ m m' : Fin d, B (bV m) (bV m') = if m = m' then 1 else 0)
    (p q : Blk) (hp : valid a d p = true) (hq : valid a d q = true) :
    (planeExtension hρ hBs hBρ hΦa hΦρ hF).bracket (blkVec bK bV p) (blkVec bK bV q) =
      comb (blkVec bK bV) (blkTable cK R Ph c₀ p q) := by
  rw [bracket_eq]
  cases p with
  | sl i =>
    have hi : i < 3 := by simpa [valid] using hp
    cases q with
    | sl j =>
      have hj : j < 3 := by simpa [valid] using hq
      simp only [blkTable, comb_emb_sl, ← slVec_lie F i j hi hj]
      simp [blkVec]
    | alg l =>
      simp [blkTable, blkVec]
    | up m =>
      interval_cases i <;>
        simp [blkTable, blkVec, planeAct_apply, slVec_zero, slVec_one, slVec_two]
    | dn m =>
      interval_cases i <;>
        simp [blkTable, blkVec, planeAct_apply, slVec_zero, slVec_one, slVec_two]
  | alg k =>
    have hk : k < a := by simpa [valid] using hp
    have ek : extend bK k = bK ⟨k, hk⟩ := extend_val bK ⟨k, hk⟩
    cases q with
    | sl j =>
      simp [blkTable, blkVec]
    | alg l =>
      have hl : l < a := by simpa [valid] using hq
      have el : extend bK l = bK ⟨l, hl⟩ := extend_val bK ⟨l, hl⟩
      simp only [blkTable, comb_emb_alg, ← hcK ⟨k, hk⟩ ⟨l, hl⟩]
      simp [blkVec, ek, el]
    | up m =>
      have hm : m < d := by simpa [valid] using hq
      have em : extend bV m = bV ⟨m, hm⟩ := extend_val bV ⟨m, hm⟩
      simp only [blkTable, comb_emb_up, ← hR ⟨k, hk⟩ ⟨m, hm⟩]
      simp [blkVec, ek, em, planeAct_apply]
    | dn m =>
      have hm : m < d := by simpa [valid] using hq
      have em : extend bV m = bV ⟨m, hm⟩ := extend_val bV ⟨m, hm⟩
      simp only [blkTable, comb_emb_dn, ← hR ⟨k, hk⟩ ⟨m, hm⟩]
      simp [blkVec, ek, em, planeAct_apply]
  | up m =>
    have hm : m < d := by simpa [valid] using hp
    have em : extend bV m = bV ⟨m, hm⟩ := extend_val bV ⟨m, hm⟩
    cases q with
    | sl j =>
      have hj : j < 3 := by simpa [valid] using hq
      interval_cases j <;>
        simp [blkTable, blkVec, planeAct_apply, slVec_zero, slVec_one, slVec_two]
    | alg l =>
      have hl : l < a := by simpa [valid] using hq
      have el : extend bK l = bK ⟨l, hl⟩ := extend_val bK ⟨l, hl⟩
      simp only [blkTable, comb_negl, comb_emb_up, ← hR ⟨l, hl⟩ ⟨m, hm⟩]
      simp [blkVec, el, em, planeAct_apply]
    | up m' =>
      have hm' : m' < d := by simpa [valid] using hq
      have em' : extend bV m' = bV ⟨m', hm'⟩ := extend_val bV ⟨m', hm'⟩
      have hB' : B (bV ⟨m, hm⟩) (bV ⟨m', hm'⟩) = if m = m' then 1 else 0 := by
        simpa using hBo ⟨m, hm⟩ ⟨m', hm'⟩
      simp only [blkTable, blkVec, em, em', planePair_apply, planeMoment_eq, map_zero,
        LinearMap.zero_apply, hB']
      by_cases h : m = m'
      · simp [h, ← hc, blkVec, ← Int.cast_smul_eq_zsmul F]
        module
      · simp [h]
    | dn m' =>
      have hm' : m' < d := by simpa [valid] using hq
      have em' : extend bV m' = bV ⟨m', hm'⟩ := extend_val bV ⟨m', hm'⟩
      have hB' : B (bV ⟨m, hm⟩) (bV ⟨m', hm'⟩) = if m = m' then 1 else 0 := by
        simpa using hBo ⟨m, hm⟩ ⟨m', hm'⟩
      simp only [blkTable, blkVec, em, em', planePair_apply, planeMoment_eq, map_zero,
        LinearMap.zero_apply, hB', comb_append, comb_emb_alg, ← hPh ⟨m, hm⟩ ⟨m', hm'⟩]
      by_cases h : m = m'
      · simp [h, ← hc, blkVec, ← Int.cast_smul_eq_zsmul F]
      · simp [h]
  | dn m =>
    have hm : m < d := by simpa [valid] using hp
    have em : extend bV m = bV ⟨m, hm⟩ := extend_val bV ⟨m, hm⟩
    cases q with
    | sl j =>
      have hj : j < 3 := by simpa [valid] using hq
      interval_cases j <;>
        simp [blkTable, blkVec, planeAct_apply, slVec_zero, slVec_one, slVec_two]
    | alg l =>
      have hl : l < a := by simpa [valid] using hq
      have el : extend bK l = bK ⟨l, hl⟩ := extend_val bK ⟨l, hl⟩
      simp only [blkTable, comb_negl, comb_emb_dn, ← hR ⟨l, hl⟩ ⟨m, hm⟩]
      simp [blkVec, el, em, planeAct_apply]
    | up m' =>
      have hm' : m' < d := by simpa [valid] using hq
      have em' : extend bV m' = bV ⟨m', hm'⟩ := extend_val bV ⟨m', hm'⟩
      have hB' : B (bV ⟨m, hm⟩) (bV ⟨m', hm'⟩) = if m = m' then 1 else 0 := by
        simpa using hBo ⟨m, hm⟩ ⟨m', hm'⟩
      simp only [blkTable, blkVec, em, em', planePair_apply, planeMoment_eq, map_zero,
        LinearMap.zero_apply, hB', comb_append, comb_negl, comb_emb_alg,
        ← hPh ⟨m, hm⟩ ⟨m', hm'⟩]
      by_cases h : m = m'
      · simp [h, ← hc, blkVec, ← Int.cast_smul_eq_zsmul F]
      · simp [h]
    | dn m' =>
      have hm' : m' < d := by simpa [valid] using hq
      have em' : extend bV m' = bV ⟨m', hm'⟩ := extend_val bV ⟨m', hm'⟩
      have hB' : B (bV ⟨m, hm⟩) (bV ⟨m', hm'⟩) = if m = m' then 1 else 0 := by
        simpa using hBo ⟨m, hm⟩ ⟨m', hm'⟩
      simp only [blkTable, blkVec, em, em', planePair_apply, planeMoment_eq, map_zero,
        LinearMap.zero_apply, hB']
      by_cases h : m = m'
      · simp [h, ← hc, blkVec, ← Int.cast_smul_eq_zsmul F]
        module
      · simp [h]

end Bracket

/-! ### The basis vectors in one row -/

/-- The block and the place of the `i`-th basis vector: first `e`, `f`, `h`, then the `a`
vectors of `K`, then the `d` vectors of each copy of `V`. -/
def dec (a d i : ℕ) : Blk :=
  if i < 3 then .sl i else if i < 3 + a then .alg (i - 3)
  else if i < 3 + a + d then .up (i - (3 + a)) else .dn (i - (3 + a + d))

/-- The index of the basis vector at a place of a block. -/
def enc (a d : ℕ) : Blk → ℕ
  | .sl i => i
  | .alg k => 3 + k
  | .up m => 3 + a + m
  | .dn m => 3 + a + d + m

/-- The block of the basis vector at a place of a block. -/
theorem dec_enc {a d : ℕ} {p : Blk} (hp : valid a d p = true) : dec a d (enc a d p) = p := by
  cases p with
  | sl i =>
    have hi : i < 3 := by simpa [valid] using hp
    simp [dec, enc, hi]
  | alg k =>
    have hk : k < a := by simpa [valid] using hp
    simp [dec, enc, hk]
  | up m =>
    have hm : m < d := by simpa [valid] using hp
    have h1 : ¬ 3 + a + m < 3 := by omega
    have h2 : ¬ 3 + a + m < 3 + a := by omega
    have h3 : 3 + a + m - (3 + a) = m := by omega
    simp [dec, enc, hm, h1, h2, h3]
  | dn m =>
    have hm : m < d := by simpa [valid] using hp
    have h1 : ¬ 3 + a + d + m < 3 := by omega
    have h2 : ¬ 3 + a + d + m < 3 + a := by omega
    have h3 : ¬ 3 + a + d + m < 3 + a + d := by omega
    have h4 : 3 + a + d + m - (3 + a + d) = m := by omega
    simp [dec, enc, h1, h2, h3, h4]

/-- The index of the block and place of the `i`-th basis vector. -/
theorem enc_dec (a d i : ℕ) : enc a d (dec a d i) = i := by
  unfold dec
  split_ifs <;> simp only [enc] <;> omega

/-- The block and place of a basis vector stand for a basis vector. -/
theorem valid_dec {a d i : ℕ} (hi : i < 3 + a + (d + d)) : valid a d (dec a d i) = true := by
  unfold dec
  split_ifs <;> simp only [valid, decide_eq_true_eq] <;> omega

/-- A list of coefficients of basis vectors by blocks as a list of coefficients of indices;
the terms that stand for no basis vector are left out. -/
def flat (a d : ℕ) (s : List (Blk × ℤ)) : List (ℕ × ℤ) :=
  (s.filter fun e => valid a d e.1).map fun e => (enc a d e.1, e.2)

/-- The table of the brackets of the basis vectors of `sl(2) ⊕ K ⊕ (k² ⊗ V)` in one row. -/
def planeTable (a d : ℕ) (cK R Ph : ℕ → ℕ → List (ℕ × ℤ)) (c₀ : ℤ) (i j : ℕ) : List (ℕ × ℤ) :=
  flat a d (blkTable cK R Ph c₀ (dec a d i) (dec a d j))

section Flat

variable {F : Type*} [Field F] {K V : Type*} [LieRing K] [LieAlgebra F K] [AddCommGroup V]
  [Module F V] {a d : ℕ} (bK : Fin a → K) (bV : Fin d → V)

omit [LieAlgebra F K] [Module F V] in
/-- The indices of a block that stand for no basis vector give the zero vector. -/
theorem blkVec_of_not_valid {p : Blk} (hp : valid a d p = false) :
    blkVec (F := F) bK bV p = 0 := by
  cases p with
  | sl i =>
    have hi : 3 ≤ i := by simpa [valid] using hp
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    have h : slVec F (3 + j) = 0 := by
      rw [Nat.add_comm]
      rfl
    rw [blkVec, h]
    rfl
  | alg k =>
    have hk : a ≤ k := by simpa [valid] using hp
    rw [blkVec, extend_of_le bK hk]
    rfl
  | up m =>
    have hm : d ≤ m := by simpa [valid] using hp
    rw [blkVec, extend_of_le bV hm]
    rfl
  | dn m =>
    have hm : d ≤ m := by simpa [valid] using hp
    rw [blkVec, extend_of_le bV hm]
    rfl

omit [LieAlgebra F K] [Module F V] in
/-- A combination of basis vectors by blocks as a combination in one row. -/
theorem comb_flat (s : List (Blk × ℤ)) :
    comb (fun i => blkVec (F := F) bK bV (dec a d i)) (flat a d s) = comb (blkVec bK bV) s := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    rw [comb_cons, ← ih]
    unfold flat
    cases h : valid a d e.1
    · rw [List.filter_cons_of_neg (by simp [h]), blkVec_of_not_valid bK bV h, smul_zero,
        zero_add]
    · rw [List.filter_cons_of_pos (by simp [h]), List.map_cons, comb_cons, dec_enc h]

end Flat

/-! ### The homogeneous basis -/

section Basis

attribute [local instance] LieRing.ofAssociativeRing

variable (F : Type*) [Field F]

/-- The coordinates of an element of `sl(2)` along `e`, `f`, `h`. -/
def slEquiv : sl (Fin 2) F ≃ₗ[F] (Fin 3 → F) where
  toFun A := ![(A : Matrix (Fin 2) (Fin 2) F) 0 1, (A : Matrix (Fin 2) (Fin 2) F) 1 0,
    (A : Matrix (Fin 2) (Fin 2) F) 0 0]
  map_add' A A' := by
    ext i
    fin_cases i <;> simp
  map_smul' r A := by
    ext i
    fin_cases i <;> simp
  invFun v := v 0 • slVec F 0 + v 1 • slVec F 1 + v 2 • slVec F 2
  left_inv A := by
    refine Subtype.ext ?_
    have h := sl_two_apply_one_one A
    simp only [AddMemClass.coe_add, SetLike.val_smul, slVec_zero, slVec_one, slVec_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h]
  right_inv v := by
    ext i
    fin_cases i <;> simp [slVec_zero, slVec_one, slVec_two]

/-- The basis `e`, `f`, `h` of `sl(2)`. -/
noncomputable def slBasis : Module.Basis (Fin 3) F (sl (Fin 2) F) :=
  Module.Basis.ofEquivFun (slEquiv F)

/-- The vectors of the basis of `sl(2)` are `e`, `f`, `h`. -/
theorem slBasis_apply (i : Fin 3) : slBasis F i = slVec F i := by
  rw [slBasis, Module.Basis.coe_ofEquivFun]
  change (Pi.single i (1 : F) : Fin 3 → F) 0 • slVec F 0 +
    (Pi.single i (1 : F) : Fin 3 → F) 1 • slVec F 1 +
    (Pi.single i (1 : F) : Fin 3 → F) 2 • slVec F 2 = _
  fin_cases i <;> simp

variable {F} {K V : Type*} [LieRing K] [LieAlgebra F K] [AddCommGroup V] [Module F V] {a d : ℕ}
  (bK : Module.Basis (Fin a) F K) (bV : Module.Basis (Fin d) F V)

/-- The basis of `sl(2) ⊕ K ⊕ (k² ⊗ V)` made of `e`, `f`, `h`, a basis of `K` and two copies of
a basis of `V`, in one row. -/
noncomputable def planeRow :
    Module.Basis (Fin (3 + a + (d + d))) F ((sl (Fin 2) F × K) × (V × V)) :=
  (((slBasis F).prod bK).prod (bV.prod bV)).reindex
    ((finSumFinEquiv.sumCongr finSumFinEquiv).trans finSumFinEquiv)

/-- The vectors of the basis in one row, by blocks. -/
theorem planeRow_apply (i : Fin (3 + a + (d + d))) :
    planeRow bK bV i = blkVec bK bV (dec a d i) := by
  obtain ⟨x, rfl⟩ := ((finSumFinEquiv.sumCongr finSumFinEquiv).trans
    (finSumFinEquiv (m := 3 + a) (n := d + d))).surjective i
  rw [planeRow, Module.Basis.reindex_apply, Equiv.symm_apply_apply]
  rcases x with (i | k) | (m | m)
  · have hv : (((finSumFinEquiv.sumCongr finSumFinEquiv).trans finSumFinEquiv
        (Sum.inl (Sum.inl i)) : Fin (3 + a + (d + d))) : ℕ) = i := rfl
    have h : dec a d (i : ℕ) = .sl i := by simp [dec]
    rw [hv, h]
    simp [blkVec, slBasis_apply]
  · have hv : (((finSumFinEquiv.sumCongr finSumFinEquiv).trans finSumFinEquiv
        (Sum.inl (Sum.inr k)) : Fin (3 + a + (d + d))) : ℕ) = 3 + k := rfl
    have h : dec a d (3 + (k : ℕ)) = .alg k := by simp [dec]
    rw [hv, h]
    simp [blkVec]
  · have hv : (((finSumFinEquiv.sumCongr finSumFinEquiv).trans finSumFinEquiv
        (Sum.inr (Sum.inl m)) : Fin (3 + a + (d + d))) : ℕ) = 3 + a + m := rfl
    have h1 : ¬ 3 + a + (m : ℕ) < 3 := by omega
    have h2 : ¬ 3 + a + (m : ℕ) < 3 + a := by omega
    have h : dec a d (3 + a + (m : ℕ)) = .up m := by simp [dec, h1, h2]
    rw [hv, h]
    simp [blkVec]
  · have hv : (((finSumFinEquiv.sumCongr finSumFinEquiv).trans finSumFinEquiv
        (Sum.inr (Sum.inr m)) : Fin (3 + a + (d + d))) : ℕ) = 3 + a + (d + m) := rfl
    have h1 : ¬ 3 + a + (d + (m : ℕ)) < 3 := by omega
    have h2 : ¬ 3 + a + (d + (m : ℕ)) < 3 + a := by omega
    have h3 : ¬ 3 + a + (d + (m : ℕ)) < 3 + a + d := by omega
    have h4 : 3 + a + (d + (m : ℕ)) - (3 + a + d) = m := by omega
    have h : dec a d (3 + a + (d + (m : ℕ))) = .dn m := by simp only [dec, h1, h2, h3, h4, if_false]
    rw [hv, h]
    simp [blkVec]

/-- The basis in one row, continued by zero, is the family of the basis vectors by blocks. -/
theorem extend_planeRow (i : ℕ) : extend (planeRow bK bV) i = blkVec bK bV (dec a d i) := by
  by_cases hi : i < 3 + a + (d + d)
  · exact (extend_val (planeRow bK bV) ⟨i, hi⟩).trans (planeRow_apply bK bV ⟨i, hi⟩)
  · rw [extend_of_le _ (Nat.not_lt.1 hi)]
    have h : valid a d (dec a d i) = false := by
      unfold dec
      split_ifs <;> simp only [valid, decide_eq_false_iff_not] <;> omega
    exact (blkVec_of_not_valid _ _ h).symm

variable {ρ : K →ₗ[F] V →ₗ[F] V} {B : V →ₗ[F] V →ₗ[F] F} {Φ : V →ₗ[F] V →ₗ[F] K} {c : F}
  (hρ : ∀ X Y v, ρ ⁅X, Y⁆ v = ρ X (ρ Y v) - ρ Y (ρ X v))
  (hBs : ∀ s t, B s t = B t s) (hBρ : ∀ X s t, B (ρ X s) t + B s (ρ X t) = 0)
  (hΦa : ∀ s t, Φ s t = -Φ t s)
  (hΦρ : ∀ X s t, ⁅X, Φ s t⁆ = Φ (ρ X s) t + Φ s (ρ X t))
  (hF : ∀ s t u, ρ (Φ t u) s + ρ (Φ s u) t = c • (B t u • s + B s u • t - (2 * B s t) • u))

/-- The homogeneous basis of `sl(2) ⊕ K ⊕ (k² ⊗ V)` made of `e`, `f`, `h`, a basis of `K` and
two copies of a basis of `V`: the first `3 + a` vectors are even and the others odd. -/
noncomputable def planeBasis :
    (planeExtension hρ hBs hBρ hΦa hΦρ hF).HomogeneousBasis (Fin (3 + a + (d + d))) where
  basis := planeRow bK bV
  degree i := if decide (3 + a ≤ (i : ℕ)) then 1 else 0
  mem_part i := by
    rw [planeRow_apply]
    by_cases h : 3 + a ≤ (i : ℕ)
    · rw [if_pos (by simpa using h)]
      refine (mem_ofPairing_part_one _ _ _ _).2 ?_
      unfold dec
      split_ifs <;> first | rfl | omega
    · rw [if_neg (by simpa using h)]
      refine (mem_ofPairing_part_zero _ _ _ _).2 ?_
      unfold dec
      split_ifs <;> first | rfl | omega

variable (cK R Ph : ℕ → ℕ → List (ℕ × ℤ)) (c₀ : ℤ)

/-- The brackets of the vectors of the basis `planeBasis` are the combinations given by the
table `planeTable`. -/
theorem bracket_planeBasis (hc : (c₀ : F) = c)
    (hcK : ∀ k l : Fin a, ⁅bK k, bK l⁆ = comb (extend bK) (cK k l))
    (hR : ∀ (k : Fin a) (m : Fin d), ρ (bK k) (bV m) = comb (extend bV) (R k m))
    (hPh : ∀ m m' : Fin d, Φ (bV m) (bV m') = comb (extend bK) (Ph m m'))
    (hBo : ∀ m m' : Fin d, B (bV m) (bV m') = if m = m' then 1 else 0)
    (i j : Fin (3 + a + (d + d))) :
    (planeExtension hρ hBs hBρ hΦa hΦρ hF).bracket
        ((planeBasis bK bV hρ hBs hBρ hΦa hΦρ hF).basis i)
        ((planeBasis bK bV hρ hBs hBρ hΦa hΦρ hF).basis j) =
      comb (extend (planeBasis bK bV hρ hBs hBρ hΦa hΦρ hF).basis)
        (planeTable a d cK R Ph c₀ i j) := by
  change (planeExtension hρ hBs hBρ hΦa hΦρ hF).bracket (planeRow bK bV i) (planeRow bK bV j) =
    comb (extend (planeRow bK bV)) (planeTable a d cK R Ph c₀ i j)
  have h : extend (planeRow bK bV) = fun i => blkVec bK bV (dec a d i) :=
    funext (extend_planeRow bK bV)
  rw [h, planeTable, comb_flat, planeRow_apply, planeRow_apply]
  exact bracket_blkVec bK bV hρ hBs hBρ hΦa hΦρ hF cK R Ph c₀ hc hcK hR hPh hBo _ _
    (valid_dec i.2) (valid_dec j.2)

end Basis

/-! ### The dual vectors -/

/-- The lists of coefficients of the dual vectors of the basis of `sl(2) ⊕ K ⊕ (k² ⊗ V)`, up to
a common factor, from the lists `dK` for the basis of `K` and the three integers `pa`, `ph`,
`pu`: the dual vectors of `e`, `f`, `h` are multiples of `f`, `e`, `h` and those of the two
copies of a basis vector of `V` are multiples of each other. -/
def blkDual (dK : ℕ → List (ℕ × ℤ)) (pa ph pu : ℤ) : Blk → List (Blk × ℤ)
  | .sl i => match i with
    | 0 => [(.sl 1, pa)]
    | 1 => [(.sl 0, pa)]
    | 2 => [(.sl 2, ph)]
    | _ => []
  | .alg k => emb .alg (dK k)
  | .up m => [(.dn m, pu)]
  | .dn m => [(.up m, -pu)]

/-- The lists of coefficients of the dual vectors, in one row. -/
def planeDual (a d : ℕ) (dK : ℕ → List (ℕ × ℤ)) (pa ph pu : ℤ) (i : ℕ) : List (ℕ × ℤ) :=
  flat a d (blkDual dK pa ph pu (dec a d i))

section Dual

attribute [local instance] LieRing.ofAssociativeRing

variable {F : Type*} [Field F] {K V : Type*} [LieRing K] [LieAlgebra F K] [AddCommGroup V]
  [Module F V] {a d : ℕ} (bK : Fin a → K) (bV : Fin d → V) {B : V →ₗ[F] V →ₗ[F] F}
  {α β δ' μ : F} (κ : LinearMap.BilinForm F K) (dK : ℕ → List (ℕ × ℤ)) (pa ph pu : ℤ)

/-- The pairings of the basis vectors with the combinations of `blkDual`, for the form
`α tr(A A') + β κ(X, X') + δ' (B(s₁, t₂) - B(s₂, t₁))`: the common factor `μ` on the diagonal
and zero elsewhere. -/
theorem form_blkVec_blkDual
    (hBo : ∀ m m' : Fin d, B (bV m) (bV m') = if m = m' then 1 else 0)
    (hdK : ∀ k l : Fin a, β * κ (bK l) (comb (extend bK) (dK k)) = if l = k then μ else 0)
    (hpa : α * pa = μ) (hph : 2 * α * ph = μ) (hpu : δ' * pu = μ)
    (p q : Blk) (hp : valid a d p = true) (hq : valid a d q = true) :
    pairingForm (planeEvenForm α β κ) (planeOddForm δ' B) (blkVec bK bV p)
      (comb (blkVec bK bV) (blkDual dK pa ph pu q)) = if p = q then μ else 0 := by
  cases p with
  | sl i =>
    have hi : i < 3 := by simpa [valid] using hp
    cases q with
    | sl j =>
      have hj : j < 3 := by simpa [valid] using hq
      interval_cases i <;> interval_cases j <;>
        simp [blkDual, blkVec, pairingForm_apply, planeEvenForm_apply,
          slVec_zero, slVec_one, slVec_two, Matrix.trace_fin_two, ← Int.cast_smul_eq_zsmul F] <;>
        first | exact hpa | linear_combination hph
    | alg l =>
      simp [blkDual, comb_emb_alg, blkVec, pairingForm_apply, planeEvenForm_apply]
    | up m =>
      simp [blkDual, blkVec, pairingForm_apply, planeEvenForm_apply,
        ← Int.cast_smul_eq_zsmul F]
    | dn m =>
      simp [blkDual, blkVec, pairingForm_apply, planeEvenForm_apply,
        ← Int.cast_smul_eq_zsmul F]
  | alg k =>
    have hk : k < a := by simpa [valid] using hp
    have ek : extend bK k = bK ⟨k, hk⟩ := extend_val bK ⟨k, hk⟩
    cases q with
    | sl j =>
      have hj : j < 3 := by simpa [valid] using hq
      interval_cases j <;>
        simp [blkDual, blkVec, pairingForm_apply, planeEvenForm_apply,
          ← Int.cast_smul_eq_zsmul F]
    | alg l =>
      have hl : l < a := by simpa [valid] using hq
      have h : β * κ (bK ⟨k, hk⟩) (comb (extend bK) (dK l)) = if k = l then μ else 0 := by
        simpa using hdK ⟨l, hl⟩ ⟨k, hk⟩
      simp only [blkDual, comb_emb_alg, blkVec, ek, pairingForm_apply, planeEvenForm_apply]
      simpa using h
    | up m =>
      simp [blkDual, blkVec, pairingForm_apply, planeEvenForm_apply,
        ← Int.cast_smul_eq_zsmul F]
    | dn m =>
      simp [blkDual, blkVec, pairingForm_apply, planeEvenForm_apply,
        ← Int.cast_smul_eq_zsmul F]
  | up m =>
    have hm : m < d := by simpa [valid] using hp
    have em : extend bV m = bV ⟨m, hm⟩ := extend_val bV ⟨m, hm⟩
    cases q with
    | sl j =>
      have hj : j < 3 := by simpa [valid] using hq
      interval_cases j <;>
        simp [blkDual, blkVec, pairingForm_apply, planeOddForm_apply,
          ← Int.cast_smul_eq_zsmul F]
    | alg l =>
      simp [blkDual, comb_emb_alg, blkVec, pairingForm_apply,
        planeOddForm_apply]
    | up m' =>
      have hm' : m' < d := by simpa [valid] using hq
      have em' : extend bV m' = bV ⟨m', hm'⟩ := extend_val bV ⟨m', hm'⟩
      have hB' : B (bV ⟨m, hm⟩) (bV ⟨m', hm'⟩) = if m = m' then 1 else 0 := by
        simpa using hBo ⟨m, hm⟩ ⟨m', hm'⟩
      by_cases h : m = m'
      · subst h
        rw [if_pos rfl] at hB'
        simp [blkDual, blkVec, pairingForm_apply, planeOddForm_apply,
          ← Int.cast_smul_eq_zsmul F, em, hB', hpu]
      · rw [if_neg h] at hB'
        simp [blkDual, blkVec, pairingForm_apply, planeOddForm_apply,
          ← Int.cast_smul_eq_zsmul F, em, em', hB', h]
    | dn m' =>
      simp [blkDual, blkVec, pairingForm_apply, planeOddForm_apply,
        ← Int.cast_smul_eq_zsmul F]
  | dn m =>
    have hm : m < d := by simpa [valid] using hp
    have em : extend bV m = bV ⟨m, hm⟩ := extend_val bV ⟨m, hm⟩
    cases q with
    | sl j =>
      have hj : j < 3 := by simpa [valid] using hq
      interval_cases j <;>
        simp [blkDual, blkVec, pairingForm_apply, planeOddForm_apply,
          ← Int.cast_smul_eq_zsmul F]
    | alg l =>
      simp [blkDual, comb_emb_alg, blkVec, pairingForm_apply,
        planeOddForm_apply]
    | up m' =>
      simp [blkDual, blkVec, pairingForm_apply, planeOddForm_apply,
        ← Int.cast_smul_eq_zsmul F]
    | dn m' =>
      have hm' : m' < d := by simpa [valid] using hq
      have em' : extend bV m' = bV ⟨m', hm'⟩ := extend_val bV ⟨m', hm'⟩
      have hB' : B (bV ⟨m, hm⟩) (bV ⟨m', hm'⟩) = if m = m' then 1 else 0 := by
        simpa using hBo ⟨m, hm⟩ ⟨m', hm'⟩
      by_cases h : m = m'
      · subst h
        rw [if_pos rfl] at hB'
        simp [blkDual, blkVec, pairingForm_apply, planeOddForm_apply,
          ← Int.cast_smul_eq_zsmul F, em, hB', hpu]
      · rw [if_neg h] at hB'
        simp [blkDual, blkVec, pairingForm_apply, planeOddForm_apply,
          ← Int.cast_smul_eq_zsmul F, em, em', hB', h]

end Dual

/-! ### The ladder operators and the Killing form -/

section Ladder

attribute [local instance] LieRing.ofAssociativeRing

variable {F : Type*} [Field F] {K V : Type*} [LieRing K] [LieAlgebra F K] [AddCommGroup V]
  [Module F V] {a d : ℕ} (bK : Module.Basis (Fin a) F K) (bV : Module.Basis (Fin d) F V)
  {ρ : K →ₗ[F] V →ₗ[F] V} {B : V →ₗ[F] V →ₗ[F] F} {Φ : V →ₗ[F] V →ₗ[F] K} {c : F}
  (hρ : ∀ X Y v, ρ ⁅X, Y⁆ v = ρ X (ρ Y v) - ρ Y (ρ X v))
  (hBs : ∀ s t, B s t = B t s) (hBρ : ∀ X s t, B (ρ X s) t + B s (ρ X t) = 0)
  (hΦa : ∀ s t, Φ s t = -Φ t s)
  (hΦρ : ∀ X s t, ⁅X, Φ s t⁆ = Φ (ρ X s) t + Φ s (ρ X t))
  (hF : ∀ s t u, ρ (Φ t u) s + ρ (Φ s u) t = c • (B t u • s + B s u • t - (2 * B s t) • u))
  {α β δ' μ : F} (κ : LinearMap.BilinForm F K) (cK R Ph : ℕ → ℕ → List (ℕ × ℤ)) (c₀ : ℤ)
  (dK : ℕ → List (ℕ × ℤ)) (pa ph pu : ℤ)

/-- The pairings of the vectors of the basis in one row with the combinations of `planeDual`:
the common factor `μ` on the diagonal and zero elsewhere. -/
theorem form_planeRow_planeDual
    (hBo : ∀ m m' : Fin d, B (bV m) (bV m') = if m = m' then 1 else 0)
    (hdK : ∀ k l : Fin a, β * κ (bK l) (comb (extend bK) (dK k)) = if l = k then μ else 0)
    (hpa : α * pa = μ) (hph : 2 * α * ph = μ) (hpu : δ' * pu = μ)
    (j i : Fin (3 + a + (d + d))) :
    pairingForm (planeEvenForm α β κ) (planeOddForm δ' B) (planeRow bK bV j)
      (comb (extend (planeRow bK bV)) (planeDual a d dK pa ph pu i)) =
        if j = i then μ else 0 := by
  have h : extend (planeRow bK bV) = fun i => blkVec bK bV (dec a d i) :=
    funext (extend_planeRow bK bV)
  have hji : dec a d j = dec a d i ↔ j = i :=
    ⟨fun e => Fin.ext (by rw [← enc_dec a d j, e, enc_dec]), fun e => by rw [e]⟩
  rw [h, planeDual, comb_flat, planeRow_apply, form_blkVec_blkDual bK bV κ dK pa ph pu hBo hdK
    hpa hph hpu _ _ (valid_dec j.2) (valid_dec i.2)]
  simp only [hji]

/-- **The ladder operators of `sl(2) ⊕ K ⊕ (k² ⊗ V)` from its tables.** For the form
`α tr(A A') + β κ(X, X') + δ' (B(s₁, t₂) - B(s₂, t₁))` and the basis `planeBasis`, the coordinate
`r` of the ladder operator with `k` rungs of `ad (w z)`, for an even basis vector `w z`, at a basis
vector `w q` is `(-1) ^ (k + 1) / μ ^ k` times the integer that the list program `ladderCoord`
computes from the tables `planeTable` and `planeDual`. -/
theorem coord_ladderOp_planeBasis
    (hmet : (planeExtension hρ hBs hBρ hΦa hΦρ hF).IsMetrized
      (pairingForm (planeEvenForm α β κ) (planeOddForm δ' B)))
    (hμ : μ ≠ 0) (hc : (c₀ : F) = c)
    (hcK : ∀ k l : Fin a, ⁅bK k, bK l⁆ = comb (extend bK) (cK k l))
    (hR : ∀ (k : Fin a) (m : Fin d), ρ (bK k) (bV m) = comb (extend bV) (R k m))
    (hPh : ∀ m m' : Fin d, Φ (bV m) (bV m') = comb (extend bK) (Ph m m'))
    (hBo : ∀ m m' : Fin d, B (bV m) (bV m') = if m = m' then 1 else 0)
    (hdK : ∀ k l : Fin a, β * κ (bK l) (comb (extend bK) (dK k)) = if l = k then μ else 0)
    (hpa : α * pa = μ) (hph : 2 * α * ph = μ) (hpu : δ' * pu = μ)
    (k : ℕ) (z q r : Fin (3 + a + (d + d))) (hz : (z : ℕ) < 3 + a) :
    (planeRow bK bV).coord r (ladderOp (planeExtension hρ hBs hBρ hΦa hΦρ hF)
        (pairingForm (planeEvenForm α β κ) (planeOddForm δ' B))
        (planeBasis bK bV hρ hBs hBρ hΦa hΦρ hF) k
        ((planeExtension hρ hBs hBρ hΦa hΦρ hF).bracket (planeRow bK bV z)) (planeRow bK bV q)) =
      (-1 : F) ^ (k + 1) * μ⁻¹ ^ k *
        (ladderCoord (3 + a + (d + d)) (planeTable a d cK R Ph c₀) (planeDual a d dK pa ph pu)
          (fun m => decide (3 + a ≤ m)) k z q r : F) :=
  coord_ladderOp hmet (planeBasis bK bV hρ hBs hBρ hΦa hΦρ hF) (fun m => decide (3 + a ≤ m))
    (fun _ => rfl) (planeTable a d cK R Ph c₀)
    (bracket_planeBasis bK bV hρ hBs hBρ hΦa hΦρ hF cK R Ph c₀ hc hcK hR hPh hBo)
    (planeDual a d dK pa ph pu) μ⁻¹
    (dualVec_eq_inv_smul_comb (hmet.isUnit_det_toMatrix _) _ hμ
      (form_planeRow_planeDual bK bV κ dK pa ph pu hBo hdK hpa hph hpu))
    k z q r (by simpa using hz)

/-- **The Killing form of `sl(2) ⊕ K ⊕ (k² ⊗ V)` from its tables**: the supertrace of
`ad (w x) ∘ ad (w y)` for two vectors of the basis is the integer that `killing` computes from
the table `planeTable`. -/
theorem supertrace_planeBasis (hc : (c₀ : F) = c)
    (hcK : ∀ k l : Fin a, ⁅bK k, bK l⁆ = comb (extend bK) (cK k l))
    (hR : ∀ (k : Fin a) (m : Fin d), ρ (bK k) (bV m) = comb (extend bV) (R k m))
    (hPh : ∀ m m' : Fin d, Φ (bV m) (bV m') = comb (extend bK) (Ph m m'))
    (hBo : ∀ m m' : Fin d, B (bV m) (bV m') = if m = m' then 1 else 0)
    (x y : Fin (3 + a + (d + d))) :
    (planeExtension hρ hBs hBρ hΦa hΦρ hF).supertrace
        ((planeExtension hρ hBs hBρ hΦa hΦρ hF).bracket (planeRow bK bV x) ∘ₗ
          (planeExtension hρ hBs hBρ hΦa hΦρ hF).bracket (planeRow bK bV y)) =
      (killing (3 + a + (d + d)) (planeTable a d cK R Ph c₀) (fun m => decide (3 + a ≤ m))
        x y : F) :=
  supertrace_bracket_comp_bracket_eq (planeBasis bK bV hρ hBs hBρ hΦa hΦρ hF)
    (fun m => decide (3 + a ≤ m)) (fun _ => rfl) (planeTable a d cK R Ph c₀)
    (bracket_planeBasis bK bV hρ hBs hBρ hΦa hΦρ hF cK R Ph c₀ hc hcK hR hPh hBo) x y

/-- **The model computation for `sl(2) ⊕ K ⊕ (k² ⊗ V)`.** Let the Lie superalgebra be simple
and metrized by the form `α tr(A A') + β κ(X, X') + δ' (B(s₁, t₂) - B(s₂, t₁))`, over an
algebraically closed field of characteristic zero, with its tables. If the list program gives
the coordinate `N` at `h` for the ladder operator with `k` rungs of `ad e` at `f`, then the Killing
form is `2 t` times the form, where `4 α t` is the Killing form of `h` with itself computed from
the table, and the ladder operator with `k` rungs has the value `(-1) ^ (k + 1) N / μ ^ k`. -/
theorem exists_hasLadderValue_planeExtension [IsAlgClosed F] [CharZero F]
    (hmet : (planeExtension hρ hBs hBρ hΦa hΦρ hF).IsMetrized
      (pairingForm (planeEvenForm α β κ) (planeOddForm δ' B)))
    (hs : (planeExtension hρ hBs hBρ hΦa hΦρ hF).IsSimple)
    (hμ : μ ≠ 0) (hc : (c₀ : F) = c)
    (hcK : ∀ k l : Fin a, ⁅bK k, bK l⁆ = comb (extend bK) (cK k l))
    (hR : ∀ (k : Fin a) (m : Fin d), ρ (bK k) (bV m) = comb (extend bV) (R k m))
    (hPh : ∀ m m' : Fin d, Φ (bV m) (bV m') = comb (extend bK) (Ph m m'))
    (hBo : ∀ m m' : Fin d, B (bV m) (bV m') = if m = m' then 1 else 0)
    (hdK : ∀ k l : Fin a, β * κ (bK l) (comb (extend bK) (dK k)) = if l = k then μ else 0)
    (hpa : α * pa = μ) (hph : 2 * α * ph = μ) (hpu : δ' * pu = μ)
    (k : ℕ) (N : ℤ)
    (hN : ladderCoord (3 + a + (d + d)) (planeTable a d cK R Ph c₀) (planeDual a d dK pa ph pu)
      (fun i => decide (3 + a ≤ i)) k 0 1 2 = N) :
    ∃ t : F, (∀ x y, (planeExtension hρ hBs hBρ hΦa hΦρ hF).supertrace
        ((planeExtension hρ hBs hBρ hΦa hΦρ hF).bracket x ∘ₗ
          (planeExtension hρ hBs hBρ hΦa hΦρ hF).bracket y) =
        2 * t * pairingForm (planeEvenForm α β κ) (planeOddForm δ' B) x y) ∧
      4 * α * t = (killing (3 + a + (d + d)) (planeTable a d cK R Ph c₀)
        (fun i => decide (3 + a ≤ i)) 2 2 : F) ∧
      (planeExtension hρ hBs hBρ hΦa hΦρ hF).HasLadderValue
        (pairingForm (planeEvenForm α β κ) (planeOddForm δ' B)) k
        ((-1) ^ (k + 1) * μ⁻¹ ^ k * N) := by
  have : FiniteDimensional F ((sl (Fin 2) F × K) × (V × V)) :=
    Module.Finite.of_basis (planeRow bK bV)
  obtain ⟨t, ht⟩ := hmet.exists_supertrace_bracket_comp_bracket hs
  have h0 : dec a d 0 = .sl 0 := rfl
  have h1 : dec a d 1 = .sl 1 := rfl
  have h2 : dec a d 2 = .sl 2 := rfl
  have e0 : planeRow bK bV ⟨0, by omega⟩ = ((slVec F 0, 0), 0) := by
    rw [planeRow_apply, h0]
    rfl
  have e1 : planeRow bK bV ⟨1, by omega⟩ = ((slVec F 1, 0), 0) := by
    rw [planeRow_apply, h1]
    rfl
  have e2 : planeRow bK bV ⟨2, by omega⟩ = ((slVec F 2, 0), 0) := by
    rw [planeRow_apply, h2]
    rfl
  have hbr : (planeExtension hρ hBs hBρ hΦa hΦρ hF).bracket (planeRow bK bV ⟨0, by omega⟩)
      (planeRow bK bV ⟨1, by omega⟩) = planeRow bK bV ⟨2, by omega⟩ := by
    rw [e0, e1, e2, bracket_eq]
    have h := slVec_lie F 0 1 (by norm_num) (by norm_num)
    simp only [slTable, comb_single, one_smul] at h
    simp [h]
  refine ⟨t, ht, ?_, ?_⟩
  · have h := supertrace_planeBasis bK bV hρ hBs hBρ hΦa hΦρ hF cK R Ph c₀ hc hcK hR hPh hBo
      ⟨2, by omega⟩ ⟨2, by omega⟩
    rw [ht, e2] at h
    rw [← h]
    simp only [pairingForm_apply, planeEvenForm_apply, slVec_two, Matrix.trace_fin_two]
    simp
    ring
  · have h := coord_ladderOp_planeBasis bK bV hρ hBs hBρ hΦa hΦρ hF κ cK R Ph c₀ dK pa ph pu hmet hμ
      hc hcK hR hPh hBo hdK hpa hph hpu k ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp)
    have h2 : (planeRow bK bV).coord ⟨2, by omega⟩ (planeRow bK bV ⟨2, by omega⟩) = 1 := by
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
    refine hmet.hasLadderValue_of_apply hs (planeBasis bK bV hρ hBs hBρ hΦa hΦρ hF)
      (z := planeRow bK bV ⟨0, by omega⟩) (y := planeRow bK bV ⟨1, by omega⟩) ?_
      ((planeRow bK bV).coord ⟨2, by omega⟩) ?_ ?_
    · rw [e0]
      exact (mem_ofPairing_part_zero _ _ _ _).2 rfl
    · rw [hbr, h2]
      exact one_ne_zero
    · rw [h, hbr, h2, mul_one]
      exact congrArg (fun m : ℤ => (-1 : F) ^ (k + 1) * μ⁻¹ ^ k * (m : F)) hN

end Ladder

end PlaneTable

end LieSuperalgebraB
