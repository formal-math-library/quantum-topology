/-
The values of edges and backward edges of a filtered cube with cyclic homology at its vertices.
-/
import Canon.Lemmas.Dowlin.PairFactorisation
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The values of the edges of a filtered cube

A square zero matrix on generators over the vertices of a cube, never lowering a vertex, has at
each vertex a differential and along each edge a block anticommuting with the differentials.  If
the homology at every vertex is cyclic, such a block has as value the scalar by which it carries
one generator to the next.  A null homotopy of a scalar on the vertices above that lowers no
coordinate but `j` gives values to the backward edges at `j`, inverse to the forward ones up to
this scalar and compatible with the other edges even where the composite of a square is zero.

## Main declarations

* `FloerLinks.GrigsbyNi.Cube.block`, `FloerLinks.GrigsbyNi.Cube.HasValue`.
* `FloerLinks.GrigsbyNi.Cube.mul_add_mul_mem`: the squares.
* `FloerLinks.GrigsbyNi.Cube.exists_backValue`: the backward edges.
-/

open Finset Function Matrix LinearMap

namespace FloerLinks.GrigsbyNi.Cube

variable {R σ : Type*} [CommRing R] [Fintype σ] {L : ℕ} (vertex : σ → Fin L → Bool)

/-- The block of a matrix between the generators over two vertices. -/
def block (A : Matrix σ σ R) (s t : Fin L → Bool) :
    Matrix {x // vertex x = s} {x // vertex x = t} R :=
  A.submatrix Subtype.val Subtype.val

/-- A block of a product, when only some vertices lie between. -/
theorem block_mul (A B : Matrix σ σ R) (s e : Fin L → Bool) (T : Finset (Fin L → Bool))
    (h : ∀ x y z, vertex x = s → vertex y = e → A x z ≠ 0 → B z y ≠ 0 → vertex z ∈ T) :
    block vertex (A * B) s e = ∑ u ∈ T, block vertex A s u * block vertex B u e := by
  classical
  refine Matrix.ext fun x y => ?_
  simp only [block, submatrix_apply, Matrix.mul_apply, Matrix.sum_apply]
  have hu : ∀ u, ∑ z : {z // vertex z = u}, A x.1 z.1 * B z.1 y.1 =
      ∑ z with vertex z = u, A x.1 z * B z y.1 := fun u =>
    (sum_subtype (univ.filter fun z => vertex z = u) (fun z => by simp)
      fun z => A x.1 z * B z y.1).symm
  simp only [hu]
  rw [sum_fiberwise_eq_sum_filter, sum_filter_of_ne]
  exact fun z _ hz => h x.1 y.1 z x.2 y.2 (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz)

variable (M : Matrix σ σ R) (z : ∀ s, {x // vertex x = s} → R)

/-- A block carries the generator of the source to `u` times that of the target, up to
boundaries. -/
def HasValue (s t : Fin L → Bool) (A : Matrix {x // vertex x = s} {x // vertex x = t} R) (u : R) :
    Prop :=
  z s ᵥ* A - u • z t ∈ LinearMap.range (block vertex M t t).vecMulLinear

variable {vertex M z} {P : (Fin L → Bool) → Ideal R}
  (hc : ∀ s, IsCyclicHomology (block vertex M s s).vecMulLinear ⊥ (P s) (z s))
  {s t e : Fin L → Bool} {A A' : Matrix {x // vertex x = s} {x // vertex x = t} R} {u u' : R}

/-- The value of a sum. -/
theorem HasValue.add (h : HasValue vertex M z s t A u) (h' : HasValue vertex M z s t A' u') :
    HasValue vertex M z s t (A + A') (u + u') := by
  have := add_mem h h'
  rw [HasValue, Matrix.vecMul_add, add_smul]
  convert this using 1
  abel

include hc

/-- The generator is a cycle. -/
theorem vecMul_gen (s : Fin L → Bool) : z s ᵥ* block vertex M s s = 0 := by
  simpa using (hc s).map_mem

/-- Multiples of a generator that are boundaries. -/
theorem smul_mem_range_iff (s : Fin L → Bool) (r : R) :
    r • z s ∈ LinearMap.range (block vertex M s s).vecMulLinear ↔ r ∈ P s := by
  have := (hc s).smul_mem_iff r
  rwa [sup_bot_eq] at this

/-- A block anticommuting with the differentials has a value. -/
theorem exists_hasValue (hA : block vertex M s s * A + A * block vertex M t t = 0) :
    ∃ u, HasValue vertex M z s t A u := by
  have h0 : (z s ᵥ* A) ᵥ* block vertex M t t = 0 := by
    rw [vecMul_vecMul, eq_neg_of_add_eq_zero_right hA, vecMul_neg, ← vecMul_vecMul,
      vecMul_gen hc, zero_vecMul, neg_zero]
  obtain ⟨r, hr⟩ := (hc t).exists_smul (z s ᵥ* A) (by simpa using h0)
  rw [sup_bot_eq] at hr
  exact ⟨r, hr⟩

/-- A null-homotopic block has the value zero. -/
theorem hasValue_homotopic (X : Matrix {x // vertex x = s} {x // vertex x = t} R) :
    HasValue vertex M z s t (block vertex M s s * X + X * block vertex M t t) 0 := by
  refine ⟨z s ᵥ* X, ?_⟩
  rw [zero_smul, sub_zero, Matrix.vecMul_add, ← vecMul_vecMul, vecMul_gen hc, zero_vecMul,
    zero_add, Matrix.vecMulLinear_apply, vecMul_vecMul]

/-- Two values of one block agree modulo the annihilator of the target. -/
theorem HasValue.diff_mem (h : HasValue vertex M z s t A u) (h' : HasValue vertex M z s t A u') :
    u - u' ∈ P t := by
  rw [← smul_mem_range_iff hc, sub_smul]
  have := sub_mem h' h
  rwa [sub_sub_sub_cancel_left] at this

/-- A value carries the annihilator of the source into that of the target. -/
theorem HasValue.annihilator_mem (h : HasValue vertex M z s t A u)
    (hA : block vertex M s s * A + A * block vertex M t t = 0) {r : R} (hr : r ∈ P s) :
    r * u ∈ P t := by
  obtain ⟨b, hb⟩ := (smul_mem_range_iff hc s r).2 hr
  rw [← smul_mem_range_iff hc, mul_smul]
  have h1 : r • (z s ᵥ* A) ∈ LinearMap.range (block vertex M t t).vecMulLinear := by
    refine ⟨-(b ᵥ* A), ?_⟩
    rw [← smul_vecMul, ← hb]
    simp only [Matrix.vecMulLinear_apply, vecMul_vecMul, neg_vecMul,
      eq_neg_of_add_eq_zero_left hA, vecMul_neg]
  have := sub_mem h1 (Submodule.smul_mem _ r h)
  rwa [smul_sub, sub_sub_cancel] at this

omit hc in
/-- The value of a product. -/
theorem HasValue.mul (h : HasValue vertex M z s t A u)
    {B : Matrix {x // vertex x = t} {x // vertex x = e} R} (h' : HasValue vertex M z t e B u')
    (hB : block vertex M t t * B + B * block vertex M e e = 0) :
    HasValue vertex M z s e (A * B) (u * u') := by
  obtain ⟨b, hb⟩ := h
  have h1 : (z s ᵥ* A - u • z t) ᵥ* B ∈ LinearMap.range (block vertex M e e).vecMulLinear := by
    refine ⟨-(b ᵥ* B), ?_⟩
    rw [← hb]
    simp only [Matrix.vecMulLinear_apply, vecMul_vecMul, neg_vecMul,
      eq_neg_of_add_eq_zero_left hB, vecMul_neg]
  have := add_mem h1 (Submodule.smul_mem _ u h')
  rw [HasValue, ← vecMul_vecMul, mul_smul]
  rw [sub_vecMul, smul_vecMul, smul_sub] at this
  convert this using 1
  abel

section Cube

variable (hM : ∀ x y, M x y ≠ 0 → vertex x ≤ vertex y) (hMM : M * M = 0)

omit hc

/-- A vertex that differs from another at most at one coordinate. -/
theorem eq_or_eq_update {p q : Fin L → Bool} {j : Fin L} {b : Bool} (h : ∀ i, i ≠ j → p i = q i)
    (hb : q j = !b) : p = q ∨ p = update q j b := by
  rcases Bool.eq_or_eq_not (p j) b with hp | hp <;> [right; left] <;> funext i <;>
    rcases eq_or_ne i j with rfl | hi <;> simp [*]

include hM hMM

/-- The block of an edge anticommutes with the differentials. -/
theorem edge_anticomm (s : Fin L → Bool) (c : Fin L) (hsc : s c = false) :
    block vertex M s s * block vertex M s (update s c true) +
      block vertex M s (update s c true) *
        block vertex M (update s c true) (update s c true) = 0 := by
  have hne : s ≠ update s c true := fun h => by simpa [hsc] using congrFun h c
  have h := block_mul vertex M M s (update s c true) {s, update s c true} fun x y w hx hy h1 h2 => by
    subst hx
    have l1 := hM x w h1
    have l2 := hy ▸ hM w y h2
    have : ∀ i, i ≠ c → vertex w i = vertex x i := fun i hi =>
      le_antisymm (by simpa [update_of_ne hi] using l2 i) (l1 i)
    rw [mem_insert, mem_singleton]
    exact eq_or_eq_update this (by simpa using hsc)
  rw [hMM, sum_pair hne] at h
  exact h.symm

include hc

/-- **The squares.**  The values of the edges round a square add up into the annihilator. -/
theorem mul_add_mul_mem (s : Fin L → Bool) (c c' : Fin L) (hne : c ≠ c') (hsc : s c = false)
    (hsc' : s c' = false) {a b a' b' : R}
    (ha : HasValue vertex M z s (update s c true) (block vertex M s (update s c true)) a)
    (hb : HasValue vertex M z (update s c true) (update (update s c true) c' true)
      (block vertex M (update s c true) (update (update s c true) c' true)) b)
    (ha' : HasValue vertex M z s (update s c' true) (block vertex M s (update s c' true)) a')
    (hb' : HasValue vertex M z (update s c' true) (update (update s c true) c' true)
      (block vertex M (update s c' true) (update (update s c true) c' true)) b') :
    a * b + a' * b' ∈ P (update (update s c true) c' true) := by
  classical
  set t := update s c true with ht
  set t' := update s c' true with ht'
  set e := update t c' true with he
  have h := block_mul vertex M M s e ({s, e} ∪ {t, t'}) fun x y w hx hy h1 h2 => by
    have l1 : s ≤ vertex w := hx ▸ hM x w h1
    have l2 : vertex w ≤ e := hy ▸ hM w y h2
    have hout : ∀ i, i ≠ c → i ≠ c' → vertex w i = s i := fun i hi hi' =>
      le_antisymm (by simpa [he, ht, update_of_ne hi, update_of_ne hi'] using l2 i) (l1 i)
    simp only [mem_union, mem_insert, mem_singleton]
    rcases hwc : vertex w c with _ | _ <;> rcases hwc' : vertex w c' with _ | _ <;>
      [left; right; right; left] <;> [left; right; left; right] <;> funext i <;>
      by_cases hi : i = c <;> by_cases hi' : i = c' <;>
      first
        | (subst hi; simp_all [update_of_ne])
        | (subst hi'; simp_all [update_of_ne])
        | simp [he, ht, ht', update_of_ne, hi, hi', hout i hi hi']
  have hdisj : Disjoint ({s, e} : Finset (Fin L → Bool)) {t, t'} := by
    simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton, not_or]
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h => ?_⟩
    · simpa [ht, hsc] using congrFun h c
    · simpa [ht', hsc'] using congrFun h c'
    · simpa [he, ht, hne.symm, hsc'] using congrFun h c'
    · simpa [he, ht, ht', hne, hsc] using congrFun h c
  have hse : s ≠ e := fun h => by simpa [he, hsc'] using congrFun h c'
  have htt : t ≠ t' := fun h => by simpa [ht, ht', hne, hsc] using congrFun h c
  rw [hMM, sum_union hdisj, sum_pair hse, sum_pair htt] at h
  have hA := edge_anticomm hM hMM t c' (by rw [ht, update_of_ne hne.symm, hsc'])
  have hA' : block vertex M t' t' * block vertex M t' e +
      block vertex M t' e * block vertex M e e = 0 := by
    have hu : e = update t' c true := by rw [he, ht, ht', update_comm hne.symm]
    rw [hu]
    exact edge_anticomm hM hMM t' c (by rw [ht', update_of_ne hne, hsc])
  have hv := (ha.mul hb hA).add (ha'.mul hb' hA')
  have heq : block vertex M s t * block vertex M t e + block vertex M s t' * block vertex M t' e =
      block vertex M s s * -block vertex M s e + -block vertex M s e * block vertex M e e := by
    rw [Matrix.mul_neg, Matrix.neg_mul]
    exact (eq_neg_of_add_eq_zero_right h.symm).trans (by abel)
  rw [heq] at hv
  simpa using hv.diff_mem hc (hasValue_homotopic hc _)

variable (j : Fin L) (o : Fin L → Bool) (ρ : R)

/-- **The backward edges at `j`.**  Let `H` be a null homotopy of `ρ` on the vertices with the
prescribed coordinates after `j` that lowers no coordinate but `j`.  Then the backward edges at
`j` there have values that carry annihilators to annihilators, invert the forward ones up to `ρ`,
and anticommute with the edges at the earlier coordinates. -/
theorem exists_backValue [DecidableEq σ]
    (hH : ∃ H : Matrix σ σ R,
      (∀ x y, H x y ≠ 0 → (∀ i, j < i → vertex x i = o i) ∧ (∀ i, j < i → vertex y i = o i) ∧
        ∀ i, i ≠ j → vertex x i ≤ vertex y i) ∧
      ∀ x y, (∀ i, j < i → vertex x i = o i) → (∀ i, j < i → vertex y i = o i) →
        (M * H + H * M) x y = if x = y then ρ else 0)
    (u : (Fin L → Bool) → Fin L → R)
    (hu : ∀ s c, s c = false →
      HasValue vertex M z s (update s c true) (block vertex M s (update s c true)) (u s c)) :
    ∃ u' : (Fin L → Bool) → R, ∀ t, t j = true → (∀ i, j < i → t i = o i) →
      (∀ r ∈ P t, r * u' t ∈ P (update t j false)) ∧
      u (update t j false) j * u' t - ρ ∈ P (update t j false) ∧
      u' t * u (update t j false) j - ρ ∈ P t ∧
      ∀ d, d < j → t d = false → u t d * u' (update t d true) + u' t * u (update t j false) d ∈
        P (update (update t j false) d true) := by
  classical
  obtain ⟨H, hH0, hHeq⟩ := hH
  let U : (Fin L → Bool) → Prop := fun p => ∀ i, j < i → p i = o i
  have hblock : ∀ p q, U p → U q → block vertex (M * H + H * M) p q =
      if p = q then block vertex ((ρ : R) • (1 : Matrix σ σ R)) p q else 0 := by
    intro p q hp hq
    refine Matrix.ext fun x y => ?_
    rw [block, submatrix_apply, hHeq x.1 y.1 (x.2.symm ▸ hp) (y.2.symm ▸ hq)]
    split_ifs with hxy hpq hpq
    · subst hpq
      simp [block, hxy]
    · exact absurd (x.2.symm.trans ((congrArg vertex hxy).trans y.2)) hpq
    · subst hpq
      simp [block, hxy]
    · rfl
  have hUj : ∀ p b, U p → U (update p j b) := fun p b hp i hi => by
    rw [update_of_ne hi.ne', hp i hi]
  -- the backward blocks anticommute
  have hanti : ∀ t, t j = true → U t →
      block vertex M t t * block vertex H t (update t j false) +
        block vertex H t (update t j false) *
          block vertex M (update t j false) (update t j false) = 0 := by
    intro t htj ht
    set s := update t j false with hs
    have hts : t ≠ s := fun h => by simpa [hs, htj] using congrFun h j
    have h1 := block_mul vertex M H t s {t} fun x y w hx hy a b => by
      refine mem_singleton.2 (funext fun i => le_antisymm ?_ (hx ▸ hM x w a i))
      rcases eq_or_ne i j with rfl | hi
      · rw [htj]; exact Bool.le_true _
      · have := (hH0 w y b).2.2 i hi
        rwa [hy, hs, update_of_ne hi] at this
    have h2 := block_mul vertex H M t s {s} fun x y w hx hy a b => by
      refine mem_singleton.2 (funext fun i => le_antisymm (hy ▸ hM w y b i) ?_)
      rcases eq_or_ne i j with rfl | hi
      · rw [hs, update_self]; exact Bool.false_le _
      · have := (hH0 x w a).2.2 i hi
        rwa [hx, ← update_of_ne (f := t) (v := false) hi, ← hs] at this
    have h := hblock t s ht (hUj t false ht)
    rw [if_neg hts, show block vertex (M * H + H * M) t s =
      block vertex (M * H) t s + block vertex (H * M) t s from rfl, h1, h2, sum_singleton,
      sum_singleton] at h
    exact h
  have hval : ∀ t, ∃ a, t j = true → U t →
      HasValue vertex M z t (update t j false) (block vertex H t (update t j false)) a := fun t =>
    if h : t j = true ∧ U t then (exists_hasValue hc (hanti t h.1 h.2)).imp fun a ha _ _ => ha
    else ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose u' hu' using hval
  have hρ : ∀ p, HasValue vertex M z p p (block vertex (ρ • (1 : Matrix σ σ R)) p p) ρ := by
    intro p
    have : block vertex (ρ • (1 : Matrix σ σ R)) p p = ρ • 1 := by
      refine Matrix.ext fun x y => ?_
      by_cases hxy : x = y <;> simp [block, hxy, Subtype.val_inj]
    rw [HasValue, this, Matrix.vecMul_smul, Matrix.vecMul_one, sub_self]
    exact zero_mem _
  refine ⟨u', fun t htj ht => ?_⟩
  set s := update t j false with hs
  have hsj : s j = false := update_self ..
  have hst : update s j true = t := by rw [hs, update_idem, ← htj, update_eq_self]
  have hU := hu' t htj ht
  have hedge := hu s j hsj
  rw [hst] at hedge
  have hne : s ≠ t := fun h => by simpa [htj, hsj] using congrFun h j
  have hEa : block vertex M s s * block vertex M s t + block vertex M s t * block vertex M t t =
      0 := by
    have := edge_anticomm hM hMM s j hsj
    rwa [hst] at this
  refine ⟨fun r hr => hU.annihilator_mem hc (hanti t htj ht) hr, ?_, ?_, fun d hdj htd => ?_⟩
  · -- the value at the lower end
    have h1 := block_mul vertex M H s s {s, t} fun x y w hx hy a b => by
      have hout : ∀ i, i ≠ j → vertex w i = s i := fun i hi =>
        le_antisymm (hy ▸ (hH0 w y b).2.2 i hi) (hx ▸ hM x w a i)
      rw [mem_insert, mem_singleton, ← hst]
      exact eq_or_eq_update hout (by simpa using hsj)
    have h2 := block_mul vertex H M s s {s} fun x y w hx hy a b => by
      refine mem_singleton.2 (funext fun i => le_antisymm (hy ▸ hM w y b i) ?_)
      rcases eq_or_ne i j with rfl | hi
      · rw [hsj]; exact Bool.false_le _
      · exact hx ▸ (hH0 x w a).2.2 i hi
    have h := hblock s s (hUj t false ht) (hUj t false ht)
    rw [if_pos rfl, show block vertex (M * H + H * M) s s =
      block vertex (M * H) s s + block vertex (H * M) s s from rfl, h1, h2, sum_singleton,
      sum_pair hne, add_right_comm] at h
    have hv := (hasValue_homotopic hc (block vertex H s s)).add (hedge.mul hU (hanti t htj ht))
    rw [h, zero_add] at hv
    exact hv.diff_mem hc (hρ s)
  · -- the value at the upper end
    have h1 := block_mul vertex M H t t {t} fun x y w hx hy a b => by
      refine mem_singleton.2 (funext fun i => le_antisymm ?_ (hx ▸ hM x w a i))
      rcases eq_or_ne i j with rfl | hi
      · rw [htj]; exact Bool.le_true _
      · exact hy ▸ (hH0 w y b).2.2 i hi
    have h2 := block_mul vertex H M t t {s, t} fun x y w hx hy a b => by
      have hout : ∀ i, i ≠ j → vertex w i = t i := fun i hi =>
        le_antisymm (hy ▸ hM w y b i) (hx ▸ (hH0 x w a).2.2 i hi)
      rw [mem_insert, mem_singleton, hs]
      exact (eq_or_eq_update (b := false) hout (by simpa using htj)).symm
    have h := hblock t t ht ht
    rw [if_pos rfl, show block vertex (M * H + H * M) t t =
      block vertex (M * H) t t + block vertex (H * M) t t from rfl, h1, h2, sum_singleton,
      sum_pair hne, add_left_comm] at h
    have hv := (hU.mul hedge hEa).add (hasValue_homotopic hc (block vertex H t t))
    rw [h, add_zero] at hv
    exact hv.diff_mem hc (hρ t)
  · -- the square with an earlier edge
    set b₂ := update t d true with hb₂
    set e := update s d true with he
    have hdj' : d ≠ j := hdj.ne
    have hb₂U : U b₂ := fun i hi => by rw [hb₂, update_of_ne (hdj.trans hi).ne', ht i hi]
    have hb₂j : b₂ j = true := by rw [hb₂, update_of_ne hdj'.symm, htj]
    have he₂ : update b₂ j false = e := by rw [hb₂, he, hs, update_comm hdj']
    have heU : U e := he₂ ▸ hUj b₂ false hb₂U
    have hsd : s d = false := by rw [hs, update_of_ne hdj', htd]
    have htne : t ≠ b₂ := fun h => by simpa [hb₂, htd] using congrFun h d
    have hte : t ≠ e := fun h => by simpa [he, hs, htd] using congrFun h d
    have h1 := block_mul vertex M H t e {t, b₂} fun x y w hx hy a b => by
      have hout : ∀ i, i ≠ d → vertex w i = t i := fun i hi => by
        refine le_antisymm ?_ (hx ▸ hM x w a i)
        rcases eq_or_ne i j with rfl | hij
        · rw [htj]; exact Bool.le_true _
        · have := (hH0 w y b).2.2 i hij
          rwa [hy, he, update_of_ne hi, hs, update_of_ne hij] at this
      rw [mem_insert, mem_singleton, hb₂]
      exact eq_or_eq_update hout (by simpa using htd)
    have h2 := block_mul vertex H M t e {s, e} fun x y w hx hy a b => by
      have hout : ∀ i, i ≠ d → vertex w i = s i := fun i hi => by
        have l2 := hy ▸ hM w y b i
        rw [he, update_of_ne hi] at l2
        refine le_antisymm l2 ?_
        rcases eq_or_ne i j with rfl | hij
        · rw [hsj]; exact Bool.false_le _
        · rw [hs, update_of_ne hij]
          exact hx ▸ (hH0 x w a).2.2 i hij
      rw [mem_insert, mem_singleton, he]
      exact eq_or_eq_update hout (by simpa using hsd)
    have hse : s ≠ e := fun h => by simpa [he, hsd] using congrFun h d
    have h := hblock t e ht heU
    rw [if_neg hte, show block vertex (M * H + H * M) t e =
      block vertex (M * H) t e + block vertex (H * M) t e from rfl, h1, h2, sum_pair htne,
      sum_pair hse] at h
    have hU₂ := hu' b₂ hb₂j hb₂U
    have hA₂ := hanti b₂ hb₂j hb₂U
    rw [he₂] at hU₂ hA₂
    have hv := ((hu t d htd).mul hU₂ hA₂).add
      (hU.mul (hu s d hsd) (edge_anticomm hM hMM s d hsd))
    have heq : block vertex M t b₂ * block vertex H b₂ e +
        block vertex H t s * block vertex M s e =
        block vertex M t t * -block vertex H t e + -block vertex H t e * block vertex M e e := by
      rw [Matrix.mul_neg, Matrix.neg_mul, ← sub_eq_zero]
      rw [← h]
      abel
    rw [heq] at hv
    simpa using hv.diff_mem hc (hasValue_homotopic hc _)

end Cube

end FloerLinks.GrigsbyNi.Cube
