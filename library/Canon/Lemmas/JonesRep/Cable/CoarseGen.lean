import Canon.Lemmas.JonesRep.Cable.Local
import Canon.Lemmas.JonesRep.Cable.Mid
import Canon.Lemmas.JonesRep.Cable.Span

/-!
# The crossings of the cables in the coarse basis

The crossing of the cables `k` and `k + 1` of the path model acts on the coarse vectors of the
cable space as the generator `k` of the face model on the graph `JonesRep.Cable.Adm r m` with
the local matrices `JonesRep.Cable.lastBlock r m`. The proof is an induction on the number of
cables:

* the crossings are products of braid matrices (`cableBraid_eq_crossProd`), and a matrix that
  intertwines two families of matrices intertwines their products (`crossProd_mul_of_forall`);
* a crossing that does not involve the last cable acts on the first cables of a glued walk
  (`transpose_glueLeft_mul_cableBraid`), and the crossing of the last two cables acts on the
  last two cables (`transpose_glueRight_mul_cableBraid`);
* the generators of a face model behave in the same way on the coarse walks
  (`gen_mulVec_snoc`, `gen_mulVec_snoc_snoc`);
* `cableBraid_mulVec_coarse_succ`: the step of the induction for a crossing that does not
  involve the last cable;
* `segCross_mulVec_midVecC`, `cableBraid_mulVec_coarse_last`: the crossing of the last two
  cables maps the vector of a middle vertex to the combination of such vectors with the
  coefficients `lastBlock`, because it preserves the cable space, which is spanned by the coarse
  vectors (`JonesRep.Cable.range_coarse`).

The main results:

* `JonesRep.Cable.cableBraid_mulVec_coarse`: the crossing `k` in the coarse coordinates is
  `JonesRep.Face.gen r (Adm r m) (lastBlock r m) n ℓ k`;
* `JonesRep.Cable.gen_mem_unitaryGroup`, `JonesRep.Cable.gen_braid`, `JonesRep.Cable.gen_comm`:
  these generators are unitary and satisfy the braid relations;
* `JonesRep.Cable.cableBraid_two_mulVec`: on the cable space of two cables the crossing is the
  scalar `lastBlock r m 1 d (m + 1) (m + 1)`.
-/

namespace JonesRep.Cable

open Matrix ArtinFamily

variable {r m n ℓ a d k N M c : ℕ}

/-! ### Products of intertwined families -/

section Transfer

variable {X Y ι : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- A matrix that intertwines the members of two families intertwines their products. -/
theorem list_prod_mul_of_forall (S : ι → Matrix X X ℂ) (T : ι → Matrix Y Y ℂ)
    (E : Matrix X Y ℂ) :
    ∀ L : List ι, (∀ i ∈ L, S i * E = E * T i) → (L.map S).prod * E = E * (L.map T).prod
  | [], _ => by simp
  | i :: L, h => by
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Matrix.mul_assoc,
      list_prod_mul_of_forall S T E L fun j hj => h j (List.mem_cons_of_mem _ hj),
      ← Matrix.mul_assoc, h i List.mem_cons_self, Matrix.mul_assoc]

/-- A matrix that intertwines the members of two families intertwines the crossings of two
cables. -/
theorem crossProd_mul_of_forall (S : ℕ → Matrix X X ℂ) (T : ℕ → Matrix Y Y ℂ)
    (E : Matrix X Y ℂ) (a b : ℕ) (h : ∀ i, i + 1 < a + b → S i * E = E * T i) :
    crossProd S a b * E = E * crossProd T a b := by
  unfold crossProd
  refine list_prod_mul_of_forall _ _ E _ fun j hj => ?_
  rw [List.mem_range] at hj
  refine list_prod_mul_of_forall S T E _ fun i hi => ?_
  rw [List.mem_reverse, List.mem_range'_1] at hi
  exact h i (by omega)

/-- The crossing of two cables in a family of unitary matrices, as a matrix. -/
theorem coe_blockProd (s : ℕ → Matrix.unitaryGroup X ℂ) (a b : ℕ) :
    ((blockProd s a b : Matrix.unitaryGroup X ℂ) : Matrix X X ℂ) =
      crossProd (fun i => (s i : Matrix X X ℂ)) a b := by
  unfold blockProd crossProd
  rw [Submonoid.coe_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  rw [Function.comp_apply, descProd_shift_eq_prod, Submonoid.coe_list_prod, List.map_map]
  rfl

end Transfer

/-- The crossing of the cables `k` and `k + 1` as a product of braid matrices. -/
theorem cableBraid_eq_crossProd (r m n ℓ k : ℕ) :
    cableBraid r m n ℓ k =
      crossProd (fun i => (fineGen r (m * n) ℓ (m * k + i) : Matrix _ _ ℂ)) m m := by
  unfold cableBraid cableUnitary
  rw [cableGen_def, coe_blockProd]
  rfl

/-! ### Gluing and the braid matrices -/

/-- The Temperley–Lieb matrices of the walks between two vertices are symmetric. -/
theorem transpose_segTL (r a k d i : ℕ) : (segTL r a k d i)ᵀ = segTL r a k d i := by
  ext p q
  rw [Matrix.transpose_apply]
  unfold segTL
  by_cases hik : i + 2 ≤ k
  · by_cases hag : ∀ j : Fin (k + 1), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j
    · have hag' : ∀ j : Fin (k + 1), (j : ℕ) ≠ i + 1 → q.1 j = p.1 j := fun j hj => (hag j hj).symm
      have e0 : p.vertex i = q.vertex i := (Seg.agree_iff p q (i + 1)).1 hag i (by omega) (by omega)
      have e2 : p.vertex (i + 2) = q.vertex (i + 2) :=
        (Seg.agree_iff p q (i + 1)).1 hag (i + 2) (by omega) (by omega)
      by_cases hflat : q.vertex i = q.vertex (i + 2)
      · rw [if_pos ⟨hik, hag', by rw [e0, e2]; exact hflat⟩, if_pos ⟨hik, hag, hflat⟩, e0,
          mul_comm]
      · rw [if_neg fun h => hflat (by rw [← e0, ← e2]; exact h.2.2), if_neg fun h => hflat h.2.2]
    · rw [if_neg fun h => hag fun j hj => (h.2.1 j hj).symm, if_neg fun h => hag h.2.1]
  · rw [if_neg fun h => hik h.1, if_neg fun h => hik h.1]

/-- The Temperley–Lieb matrices of the path model are symmetric. -/
theorem transpose_fineTL (r N ℓ i : ℕ) : (fineTL r N ℓ i)ᵀ = fineTL r N ℓ i := by
  rw [fineTL_eq_segTL]
  exact transpose_segTL r 1 N ℓ i

/-- The value of a vector at a walk glued to `t`. -/
theorem transpose_glueLeft_mulVec (t : Seg r c k ℓ) (h : N + k = M) (u : Path r M ℓ → ℂ)
    (π : Path r N c) : ((glueLeft t h)ᵀ *ᵥ u) π = u (π.glue t h) := by
  rw [Matrix.mulVec, dotProduct]
  simp only [Matrix.transpose_apply, glueLeft, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (π.glue t h) u, if_pos (Finset.mem_univ _)]

/-- The value of a vector at a walk glued from `π`. -/
theorem transpose_glueRight_mulVec (π : Path r N c) (h : N + k = M) (u : Path r M ℓ → ℂ)
    (t : Seg r c k ℓ) : ((glueRight π h)ᵀ *ᵥ u) t = u (π.glue t h) := by
  rw [Matrix.mulVec, dotProduct]
  simp only [Matrix.transpose_apply, glueRight, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (π.glue t h) u, if_pos (Finset.mem_univ _)]

/-- A braid matrix that changes a walk before the time `N` acts on the first `N` steps. -/
theorem transpose_glueLeft_mul_fineGen (t : Seg r c k ℓ) (h : N + k = M) {i : ℕ}
    (hi : i + 2 ≤ N) :
    (glueLeft t h)ᵀ * (fineGen r M ℓ i : Matrix (Path r M ℓ) (Path r M ℓ) ℂ) =
      (fineGen r N c i : Matrix (Path r N c) (Path r N c) ℂ) * (glueLeft t h)ᵀ := by
  have hL := congrArg Matrix.transpose (fineTL_mul_glueLeft (r := r) (ℓ := ℓ) t h hi)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, transpose_fineTL, transpose_fineTL] at hL
  rw [coe_fineGen (by omega), coe_fineGen (by omega), Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, hL, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul]

/-- The braid matrices of the walks of `k` steps between two vertices. -/
theorem transpose_glueRight_mul_fineGen (π : Path r N c) (h : N + k = M) {i : ℕ}
    (hi : i + 2 ≤ k) :
    (glueRight π h)ᵀ * (fineGen r M ℓ (N + i) : Matrix (Path r M ℓ) (Path r M ℓ) ℂ) =
      segGen r c k ℓ i * (glueRight π h)ᵀ := by
  have hR := congrArg Matrix.transpose (fineTL_mul_glueRight (r := r) (ℓ := ℓ) π h i)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, transpose_fineTL, transpose_segTL] at hR
  rw [coe_fineGen (by omega), segGen, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, hR, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul]

/-- The crossing of two cables among the first `n` of `n + 1` cables acts on the first `n`
cables of a glued walk. -/
theorem transpose_glueLeft_mul_cableBraid (t : Seg r a m ℓ) (hk : k + 2 ≤ n) :
    (glueLeft t (mul_add_eq m n))ᵀ * cableBraid r m (n + 1) ℓ k =
      cableBraid r m n a k * (glueLeft t (mul_add_eq m n))ᵀ := by
  rw [cableBraid_eq_crossProd, cableBraid_eq_crossProd]
  refine (crossProd_mul_of_forall _ _ _ m m fun i hi => ?_).symm
  have h1 : m * (k + 2) ≤ m * n := Nat.mul_le_mul_left m hk
  have h2 : m * (k + 2) = m * k + (m + m) := by ring
  exact (transpose_glueLeft_mul_fineGen t (mul_add_eq m n) (by omega)).symm

/-- The crossing of the last two of `n + 2` cables acts on the last two cables of a glued
walk. -/
theorem transpose_glueRight_mul_cableBraid (π : Path r (m * n) a)
    (e : m * n + (m + m) = m * (n + 2)) :
    (glueRight π e)ᵀ * cableBraid r m (n + 2) ℓ n = segCross r m a ℓ * (glueRight π e)ᵀ := by
  rw [cableBraid_eq_crossProd, segCross]
  refine (crossProd_mul_of_forall _ _ _ m m fun i hi => ?_).symm
  exact (transpose_glueRight_mul_fineGen π e (by omega)).symm

/-! ### The generators of the face model and the last cables -/

/-- Two coarse walks take the same values away from the position `s` exactly when they have the
same vertices away from this position. -/
theorem CPath.agree_iff (p q : CPath r m n ℓ) (s : ℕ) :
    (∀ j : Fin (n + 1), (j : ℕ) ≠ s → p.1 j = q.1 j) ↔
      ∀ j, j ≤ n → j ≠ s → p.vertex j = q.vertex j := by
  constructor
  · intro h j hj hjs
    rw [p.vertex_of_lt (by omega), q.vertex_of_lt (by omega), h ⟨j, by omega⟩ hjs]
  · intro h j hjs
    apply Fin.ext
    have e := h j (by omega) hjs
    rwa [p.vertex_of_lt j.isLt, q.vertex_of_lt j.isLt] at e

/-- A generator of the face model that does not change the last vertex before the end acts on
the coarse walks without their last cable. -/
theorem gen_mulVec_snoc (B : ℕ → ℕ → ℕ → ℕ → ℂ) (hk : k + 2 ≤ n) (v : CPath r m (n + 1) ℓ → ℂ)
    (h : Adm r m a ℓ) (c : CPath r m n a) :
    (Face.gen r (Adm r m) B (n + 1) ℓ k *ᵥ v) (c.snoc h) =
      (Face.gen r (Adm r m) B n a k *ᵥ fun c' : CPath r m n a => v (c'.snoc h)) c := by
  rw [Matrix.mulVec, dotProduct, CPath.sum_eq_sum_snoc,
    Finset.sum_eq_single (⟨a, h.lt_left⟩ : Fin r)]
  · rw [dif_pos h, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun c' _ => ?_
    congr 1
    rw [Face.gen_apply, Face.gen_apply]
    have hiff : (∀ j : Fin (n + 1 + 1), (j : ℕ) ≠ k + 1 → (c.snoc h).1 j = (c'.snoc h).1 j) ↔
        ∀ j : Fin (n + 1), (j : ℕ) ≠ k + 1 → c.1 j = c'.1 j := by
      rw [CPath.agree_iff, CPath.agree_iff]
      constructor
      · intro hh j hj hjk
        have := hh j (by omega) hjk
        rwa [CPath.vertex_snoc_of_le c h hj, CPath.vertex_snoc_of_le c' h hj] at this
      · intro hh j hj hjk
        by_cases hjn : j ≤ n
        · rw [CPath.vertex_snoc_of_le c h hjn, CPath.vertex_snoc_of_le c' h hjn]
          exact hh j hjn hjk
        · obtain rfl : j = n + 1 := by omega
          rw [Face.Walk.vertex_last, Face.Walk.vertex_last]
    rw [CPath.vertex_snoc_of_le c' h (by omega : k ≤ n),
      CPath.vertex_snoc_of_le c' h (by omega : k + 2 ≤ n),
      CPath.vertex_snoc_of_le c' h (by omega : k + 1 ≤ n),
      CPath.vertex_snoc_of_le c h (by omega : k + 1 ≤ n)]
    exact if_congr hiff rfl rfl
  · intro b _ hb
    by_cases hb' : Adm r m b ℓ
    · rw [dif_pos hb']
      refine Finset.sum_eq_zero fun c' _ => ?_
      rw [Face.gen_apply, if_neg, zero_mul]
      intro hh
      rw [CPath.agree_iff] at hh
      have := hh n (by omega) (by omega)
      rw [CPath.vertex_snoc_self, CPath.vertex_snoc_self] at this
      exact hb (Fin.ext this.symm)
    · rw [dif_neg hb']
  · intro hh
    exact absurd (Finset.mem_univ _) hh

/-- The last generator of the face model changes the vertex before the end through the matrix
`B a ℓ`. -/
theorem gen_mulVec_snoc_snoc (B : ℕ → ℕ → ℕ → ℕ → ℂ) (v : CPath r m (n + 2) ℓ → ℂ) {x : ℕ}
    (h1 : Adm r m a x) (h2 : Adm r m x ℓ) (c : CPath r m n a) :
    (Face.gen r (Adm r m) B (n + 2) ℓ n *ᵥ v) ((c.snoc h1).snoc h2) =
      ∑ y : Fin r, if h : Adm r m a y ∧ Adm r m y ℓ then
        B a ℓ x y * v ((c.snoc h.1).snoc h.2) else 0 := by
  rw [Matrix.mulVec, dotProduct, CPath.sum_eq_sum_snoc]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy2 : Adm r m y ℓ
  · rw [dif_pos hy2]
    by_cases hy1 : Adm r m a y
    · rw [dif_pos ⟨hy1, hy2⟩]
      have hsum : ∀ F : CPath r m (n + 1) y → ℂ, ∑ c', F c' =
          ∑ b : Fin r, if h : Adm r m b y then ∑ c' : CPath r m n b, F (c'.snoc h) else 0 :=
        fun F => CPath.sum_eq_sum_snoc F
      rw [hsum, Finset.sum_eq_single (⟨a, h1.lt_left⟩ : Fin r)]
      · rw [dif_pos hy1, Finset.sum_eq_single c]
        · rw [Face.gen_apply, if_pos, Face.Walk.vertex_last,
            CPath.vertex_snoc_of_le _ hy2 (by omega : n ≤ n + 1), CPath.vertex_snoc_self,
            CPath.vertex_snoc_self, CPath.vertex_snoc_self]
          rw [CPath.agree_iff]
          intro j hj hjn
          by_cases hjn' : j ≤ n
          · rw [CPath.vertex_snoc_of_le _ h2 (by omega), CPath.vertex_snoc_of_le _ hy2 (by omega),
              CPath.vertex_snoc_of_le _ h1 hjn', CPath.vertex_snoc_of_le _ hy1 hjn']
          · obtain rfl : j = n + 2 := by omega
            rw [Face.Walk.vertex_last, Face.Walk.vertex_last]
        · intro c' _ hc'
          rw [Face.gen_apply, if_neg, zero_mul]
          intro hh
          rw [CPath.agree_iff] at hh
          refine hc' (CPath.ext_vertex fun j hj => ?_)
          have := hh j (by omega) (by omega)
          rw [CPath.vertex_snoc_of_le _ h2 (by omega), CPath.vertex_snoc_of_le _ hy2 (by omega),
            CPath.vertex_snoc_of_le _ h1 hj, CPath.vertex_snoc_of_le _ hy1 hj] at this
          exact this.symm
        · intro hh
          exact absurd (Finset.mem_univ _) hh
      · intro b _ hb
        by_cases hb' : Adm r m b y
        · rw [dif_pos hb']
          refine Finset.sum_eq_zero fun c' _ => ?_
          rw [Face.gen_apply, if_neg, zero_mul]
          intro hh
          rw [CPath.agree_iff] at hh
          have := hh n (by omega) (by omega)
          rw [CPath.vertex_snoc_of_le _ h2 (by omega), CPath.vertex_snoc_of_le _ hy2 (by omega),
            CPath.vertex_snoc_self, CPath.vertex_snoc_self] at this
          exact hb (Fin.ext this.symm)
        · rw [dif_neg hb']
      · intro hh
        exact absurd (Finset.mem_univ _) hh
    · rw [dif_neg fun h => hy1 h.1]
      refine Finset.sum_eq_zero fun c' _ => ?_
      rw [Face.gen_apply, if_neg, zero_mul]
      intro hh
      rw [CPath.agree_iff] at hh
      have := hh n (by omega) (by omega)
      rw [CPath.vertex_snoc_of_le _ h2 (by omega), CPath.vertex_snoc_self,
        CPath.vertex_snoc_of_le _ hy2 (by omega)] at this
      apply hy1
      have hadm := c'.adm (j := n) (by omega)
      rwa [← this, Face.Walk.vertex_last] at hadm
  · rw [dif_neg hy2, dif_neg fun h => hy2 h.2]

/-! ### The step of the induction on the number of cables -/

/-- The step of the induction on the number of cables for a crossing that does not involve the
last cable. -/
theorem cableBraid_mulVec_coarse_succ (B : ℕ → ℕ → ℕ → ℕ → ℂ) (hk : k + 2 ≤ n)
    (ih : ∀ (a : ℕ) (v : CPath r m n a → ℂ), cableBraid r m n a k *ᵥ coarse r m n a v =
      coarse r m n a (Face.gen r (Adm r m) B n a k *ᵥ v))
    (v : CPath r m (n + 1) ℓ → ℂ) :
    cableBraid r m (n + 1) ℓ k *ᵥ coarse r m (n + 1) ℓ v =
      coarse r m (n + 1) ℓ (Face.gen r (Adm r m) B (n + 1) ℓ k *ᵥ v) := by
  funext p
  have hp := Path.glue_take_drop p (mul_add_eq m n) (p.vertex (m * n)) rfl
  generalize p.take (mul_add_eq m n) (p.vertex (m * n)) rfl = π at hp
  generalize p.drop (mul_add_eq m n) (p.vertex (m * n)) rfl = t at hp
  generalize p.vertex (m * n) = a at π t hp
  subst hp
  have key : (glueLeft t (mul_add_eq m n))ᵀ *ᵥ coarse r m (n + 1) ℓ v =
      if h : Adm r m a ℓ then
        ((segEta t / Real.sqrt (segNorm r a m ℓ) : ℝ) : ℂ) •
          coarse r m n a (fun c : CPath r m n a => v (c.snoc h))
      else 0 := by
    funext π'
    rw [transpose_glueLeft_mulVec, coarse_glue]
    split_ifs with h
    · rw [Pi.smul_apply, smul_eq_mul, mul_comm]
    · rfl
  rw [← transpose_glueLeft_mulVec t (mul_add_eq m n)
      (cableBraid r m (n + 1) ℓ k *ᵥ coarse r m (n + 1) ℓ v) π, Matrix.mulVec_mulVec,
    transpose_glueLeft_mul_cableBraid t hk, ← Matrix.mulVec_mulVec, key, coarse_glue]
  by_cases h : Adm r m a ℓ
  · have e : (fun c : CPath r m n a => (Face.gen r (Adm r m) B (n + 1) ℓ k *ᵥ v) (c.snoc h)) =
        Face.gen r (Adm r m) B n a k *ᵥ fun c : CPath r m n a => v (c.snoc h) :=
      funext fun c => gen_mulVec_snoc B hk v h c
    rw [dif_pos h, dif_pos h, Matrix.mulVec_smul, ih, Pi.smul_apply, smul_eq_mul, mul_comm, e]
  · rw [dif_neg h, dif_neg h, Matrix.mulVec_zero]
    rfl

/-! ### The last two cables -/

/-- The part of a function on the coarse walks of `n + 2` cables on the walks with the vertices
`a` and `x` before the last two cables and between them. -/
noncomputable def slice (v : CPath r m (n + 2) ℓ → ℂ) (a x : ℕ) : CPath r m n a → ℂ := fun c =>
  if h : Adm r m a x ∧ Adm r m x ℓ then v ((c.snoc h.1).snoc h.2) else 0

/-- When the steps from `a` to `x` and from `x` to `ℓ` are admissible, the value of `slice v a x` at
a coarse walk `c` is the value of `v` at `c` with these two cables added. -/
theorem slice_of_adm (v : CPath r m (n + 2) ℓ → ℂ) {x : ℕ} (h1 : Adm r m a x)
    (h2 : Adm r m x ℓ) (c : CPath r m n a) : slice v a x c = v ((c.snoc h1).snoc h2) :=
  dif_pos ⟨h1, h2⟩

/-- The function `slice v a x` is zero unless the steps from `a` to `x` and from `x` to `ℓ` are both
admissible. -/
theorem slice_of_not_adm (v : CPath r m (n + 2) ℓ → ℂ) {x : ℕ}
    (h : ¬ (Adm r m a x ∧ Adm r m x ℓ)) : slice v a x = 0 :=
  funext fun _ => dif_neg h

/-- The image of the coarse isometry of `n + 2` cables at a glued walk, through the slices. -/
theorem coarse_glue_two_slice (v : CPath r m (n + 2) ℓ → ℂ) (π : Path r (m * n) a)
    (t : Seg r a (m + m) ℓ) :
    coarse r m (n + 2) ℓ v (π.glue t (mul_add_add_eq m n)) =
      ∑ x : Fin r, coarse r m n a (slice v a x) π * (midVec r m a ℓ x t : ℂ) := by
  rw [coarse_glue_two]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : Adm r m a x ∧ Adm r m x ℓ
  · have e : slice v a x = fun c : CPath r m n a => v ((c.snoc h.1).snoc h.2) :=
      funext fun c => slice_of_adm v h.1 h.2 c
    rw [dif_pos h, e]
  · rw [dif_neg h, slice_of_not_adm v h, map_zero, Pi.zero_apply, zero_mul]

/-- The slices of the image of a function under the last generator of a face model. -/
theorem slice_gen_mulVec (B : ℕ → ℕ → ℕ → ℕ → ℂ) (v : CPath r m (n + 2) ℓ → ℂ) (a x : ℕ) :
    slice (Face.gen r (Adm r m) B (n + 2) ℓ n *ᵥ v) a x =
      if Adm r m a x ∧ Adm r m x ℓ then ∑ y : Fin r, B a ℓ x y • slice v a y else 0 := by
  by_cases h : Adm r m a x ∧ Adm r m x ℓ
  · rw [if_pos h]
    funext c
    rw [slice_of_adm _ h.1 h.2, gen_mulVec_snoc_snoc, Finset.sum_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : Adm r m a y ∧ Adm r m y ℓ
    · rw [dif_pos hy, Pi.smul_apply, smul_eq_mul, slice_of_adm v hy.1 hy.2]
    · rw [dif_neg hy, slice_of_not_adm v hy, smul_zero, Pi.zero_apply]
  · rw [if_neg h, slice_of_not_adm _ h]

/-- A coarse walk has a walk at which its coarse vector does not vanish. -/
theorem exists_coarseVec_ne_zero (c : CPath r m n a) : ∃ π, coarseVec r m n a c π ≠ 0 := by
  by_contra hcon
  have hcon' : ∀ π, coarseVec r m n a c π = 0 := fun π => by
    by_contra h
    exact hcon ⟨π, h⟩
  have h := sum_coarseVec_sq n c
  simp [hcon'] at h

/-- The vector of a middle vertex, with complex entries. -/
noncomputable def midVecC (r m a d x : ℕ) : Seg r a (m + m) d → ℂ := fun t =>
  (midVec r m a d x t : ℂ)

/-- The values of the image of the coarse isometry of `n + 2` cables at the walks glued from
`π`, as a combination of the vectors of the middle vertices. -/
theorem transpose_glueRight_mulVec_coarse (v : CPath r m (n + 2) ℓ → ℂ) (π : Path r (m * n) a) :
    (glueRight π (mul_add_add_eq m n))ᵀ *ᵥ coarse r m (n + 2) ℓ v =
      ∑ x : Fin r, coarse r m n a (slice v a x) π • midVecC r m a ℓ x := by
  funext t
  rw [transpose_glueRight_mulVec, coarse_glue_two_slice, Finset.sum_apply]
  rfl

/-- The crossing of two cables maps the vector of an admissible middle vertex to a combination
of such vectors, when the first vertex is the end of a coarse walk. -/
theorem exists_segCross_mulVec_midVecC
    (hspan : cableSpace r m (n + 2) ℓ ≤ LinearMap.range (coarse r m (n + 2) ℓ))
    (c : CPath r m n a) {x : ℕ} (h1 : Adm r m a x) (h2 : Adm r m x ℓ) :
    ∃ μ : Fin r → ℂ, segCross r m a ℓ *ᵥ midVecC r m a ℓ x = ∑ y : Fin r, μ y • midVecC r m a ℓ y ∧
      ∀ y : Fin r, ¬ (Adm r m a y ∧ Adm r m y ℓ) → μ y = 0 := by
  obtain ⟨π₀, hπ₀⟩ := exists_coarseVec_ne_zero c
  have hw := coarseVec_mem_cableSpace ((c.snoc h1).snoc h2)
  obtain ⟨v', hv'⟩ := hspan (cableBraid_mulVec_mem (k := n) le_rfl hw)
  have h3 : (glueRight π₀ (mul_add_add_eq m n))ᵀ *ᵥ
      (fun p => (coarseVec r m (n + 2) ℓ ((c.snoc h1).snoc h2) p : ℂ)) =
      (coarseVec r m n a c π₀ : ℂ) • midVecC r m a ℓ x := by
    funext t
    rw [transpose_glueRight_mulVec, coarseVec_snoc_snoc_glue, Pi.smul_apply, smul_eq_mul, midVecC]
    push_cast
    rfl
  have h4 : (glueRight π₀ (mul_add_add_eq m n))ᵀ *ᵥ (cableBraid r m (n + 2) ℓ n *ᵥ
      (fun p => (coarseVec r m (n + 2) ℓ ((c.snoc h1).snoc h2) p : ℂ))) =
      segCross r m a ℓ *ᵥ ((glueRight π₀ (mul_add_add_eq m n))ᵀ *ᵥ
        (fun p => (coarseVec r m (n + 2) ℓ ((c.snoc h1).snoc h2) p : ℂ))) := by
    rw [Matrix.mulVec_mulVec, transpose_glueRight_mul_cableBraid, ← Matrix.mulVec_mulVec]
  rw [← hv', transpose_glueRight_mulVec_coarse, h3, Matrix.mulVec_smul] at h4
  have hκ : (coarseVec r m n a c π₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hπ₀
  refine ⟨fun y => (coarseVec r m n a c π₀ : ℂ)⁻¹ * coarse r m n a (slice v' a y) π₀, ?_, ?_⟩
  · have h5 : segCross r m a ℓ *ᵥ midVecC r m a ℓ x =
        (coarseVec r m n a c π₀ : ℂ)⁻¹ •
          ((coarseVec r m n a c π₀ : ℂ) • segCross r m a ℓ *ᵥ midVecC r m a ℓ x) := by
      rw [smul_smul, inv_mul_cancel₀ hκ, one_smul]
    rw [h5, ← h4, Finset.smul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [smul_smul]
  · intro y hy
    show (coarseVec r m n a c π₀ : ℂ)⁻¹ * coarse r m n a (slice v' a y) π₀ = 0
    rw [slice_of_not_adm v' hy, map_zero, Pi.zero_apply, mul_zero]

/-- The entries of `lastBlock` are the coefficients of the image of the vector of a middle
vertex under the crossing of two cables. -/
theorem segCross_mulVec_midVecC
    (hspan : cableSpace r m (n + 2) ℓ ≤ LinearMap.range (coarse r m (n + 2) ℓ))
    (c : CPath r m n a) {x : ℕ} (h1 : Adm r m a x) (h2 : Adm r m x ℓ) :
    segCross r m a ℓ *ᵥ midVecC r m a ℓ x =
      ∑ y : Fin r, if Adm r m a y ∧ Adm r m y ℓ then lastBlock r m a ℓ y x • midVecC r m a ℓ y
        else 0 := by
  obtain ⟨μ, hμ, hμ0⟩ := exists_segCross_mulVec_midVecC hspan c h1 h2
  have key : ∀ y : Fin r, Adm r m a y ∧ Adm r m y ℓ → lastBlock r m a ℓ y x = μ y := by
    intro y hy
    have e1 : lastBlock r m a ℓ y x =
        ∑ t, (midVec r m a ℓ y t : ℂ) * (segCross r m a ℓ *ᵥ midVecC r m a ℓ x) t := by
      unfold lastBlock
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t' _ => by rw [mul_assoc]; rfl
    rw [e1, hμ]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have e2 : ∀ y' : Fin r, ∑ t, (midVec r m a ℓ y t : ℂ) * (μ y' * midVecC r m a ℓ y' t) =
        μ y' * if y = y' then 1 else 0 := by
      intro y'
      have hM := sum_midVec_mul_midVec (y := (y' : ℕ)) hy.1 hy.2
      have hM' : ∑ t, (midVec r m a ℓ y t : ℂ) * (midVec r m a ℓ y' t : ℂ) =
          if y = y' then 1 else 0 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_zero, ← apply_ite Complex.ofReal,
          ← if_congr (Fin.val_inj (a := y) (b := y')) rfl rfl, ← hM]
        push_cast
        rfl
      rw [← hM', Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [midVecC]; ring
    simp only [e2, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ y μ, if_pos (Finset.mem_univ _)]
  rw [hμ]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : Adm r m a y ∧ Adm r m y ℓ
  · rw [if_pos hy, key y hy]
  · rw [if_neg hy, hμ0 y hy, zero_smul]

/-- The crossing of the last two cables acts in the coarse basis through the matrices
`lastBlock`. -/
theorem cableBraid_mulVec_coarse_last
    (hspan : cableSpace r m (n + 2) ℓ ≤ LinearMap.range (coarse r m (n + 2) ℓ))
    (v : CPath r m (n + 2) ℓ → ℂ) :
    cableBraid r m (n + 2) ℓ n *ᵥ coarse r m (n + 2) ℓ v =
      coarse r m (n + 2) ℓ (Face.gen r (Adm r m) (lastBlock r m) (n + 2) ℓ n *ᵥ v) := by
  funext p
  have hp := Path.glue_take_drop p (mul_add_add_eq m n) (p.vertex (m * n)) rfl
  generalize p.take (mul_add_add_eq m n) (p.vertex (m * n)) rfl = π at hp
  generalize p.drop (mul_add_add_eq m n) (p.vertex (m * n)) rfl = t at hp
  generalize p.vertex (m * n) = a at π t hp
  subst hp
  rw [← transpose_glueRight_mulVec π (mul_add_add_eq m n)
      (cableBraid r m (n + 2) ℓ n *ᵥ coarse r m (n + 2) ℓ v) t, Matrix.mulVec_mulVec,
    transpose_glueRight_mul_cableBraid, ← Matrix.mulVec_mulVec,
    transpose_glueRight_mulVec_coarse, coarse_glue_two_slice, Matrix.mulVec_sum,
    Finset.sum_apply]
  by_cases hne : Nonempty (CPath r m n a)
  · obtain ⟨c₀⟩ := hne
    have hL : ∀ x : Fin r,
        (segCross r m a ℓ *ᵥ (coarse r m n a (slice v a x) π • midVecC r m a ℓ x)) t =
          ∑ y : Fin r, if Adm r m a y ∧ Adm r m y ℓ then
            coarse r m n a (slice v a x) π * (lastBlock r m a ℓ y x * midVecC r m a ℓ y t)
          else 0 := by
      intro x
      by_cases hx : Adm r m a x ∧ Adm r m x ℓ
      · rw [Matrix.mulVec_smul, segCross_mulVec_midVecC hspan c₀ hx.1 hx.2, Pi.smul_apply,
          Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs
        · rfl
        · simp
      · rw [slice_of_not_adm v hx, map_zero, Pi.zero_apply, zero_smul, Matrix.mulVec_zero]
        simp
    have hR : ∀ y : Fin r,
        coarse r m n a (slice (Face.gen r (Adm r m) (lastBlock r m) (n + 2) ℓ n *ᵥ v) a y) π *
            (midVec r m a ℓ y t : ℂ) =
          ∑ x : Fin r, if Adm r m a y ∧ Adm r m y ℓ then
            coarse r m n a (slice v a x) π * (lastBlock r m a ℓ y x * midVecC r m a ℓ y t)
          else 0 := by
      intro y
      rw [slice_gen_mulVec]
      by_cases hy : Adm r m a y ∧ Adm r m y ℓ
      · simp only [if_pos hy]
        rw [map_sum, Finset.sum_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_smul, Pi.smul_apply, smul_eq_mul, midVecC]
        ring
      · simp only [if_neg hy]
        rw [map_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    simp only [hL, hR]
    exact Finset.sum_comm
  · have h0 : ∀ u : CPath r m n a → ℂ, coarse r m n a u π = 0 := by
      intro u
      rw [coarse_apply]
      exact Finset.sum_eq_zero fun c _ => absurd ⟨c⟩ hne
    simp only [h0, zero_smul, Matrix.mulVec_zero, Pi.zero_apply, zero_mul]

/-! ### The crossings in the coarse basis -/

/-- The induction on the number of cables. -/
theorem cableBraid_mulVec_coarse_aux : ∀ (n : ℕ) {k ℓ : ℕ}, k + 2 ≤ n →
    ∀ v : CPath r m n ℓ → ℂ, cableBraid r m n ℓ k *ᵥ coarse r m n ℓ v =
      coarse r m n ℓ (Face.gen r (Adm r m) (lastBlock r m) n ℓ k *ᵥ v)
  | 0, k, _, hk, _ => absurd hk (by omega)
  | n + 1, k, ℓ, hk, v => by
    by_cases hkn : k + 2 ≤ n
    · exact cableBraid_mulVec_coarse_succ (lastBlock r m) hkn
        (fun a v => cableBraid_mulVec_coarse_aux n hkn v) v
    · obtain rfl : n = k + 1 := by omega
      exact cableBraid_mulVec_coarse_last (range_coarse r m (k + 2) ℓ).ge v

/-- **The crossings of the cables in the coarse basis.** The crossing of the cables `k` and
`k + 1` acts on the cable space, in the coordinates of the coarse vectors, as the generator `k`
of the face model on the graph `Adm r m` with the local matrices `lastBlock r m`: it changes
the vertex `k + 1` of a coarse walk only. -/
theorem cableBraid_mulVec_coarse (hk : k + 2 ≤ n) (v : CPath r m n ℓ → ℂ) :
    cableBraid r m n ℓ k *ᵥ coarse r m n ℓ v =
      coarse r m n ℓ (Face.gen r (Adm r m) (lastBlock r m) n ℓ k *ᵥ v) :=
  cableBraid_mulVec_coarse_aux n hk v

/-- The same as an identity of matrices. -/
theorem cableBraid_mul_colMatrix (hk : k + 2 ≤ n) :
    cableBraid r m n ℓ k * colMatrix (coarseVec r m n ℓ) =
      colMatrix (coarseVec r m n ℓ) * Face.gen r (Adm r m) (lastBlock r m) n ℓ k := by
  apply Matrix.mulVec_injective
  funext v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact cableBraid_mulVec_coarse hk v

/-- The generators of the face model are the matrices of the crossings in the coarse
vectors. -/
theorem cgen_eq_gen (hk : k + 2 ≤ n) :
    cgen r m n ℓ k = Face.gen r (Adm r m) (lastBlock r m) n ℓ k := by
  unfold cgen compress
  rw [Matrix.mul_assoc, cableBraid_mul_colMatrix hk, ← Matrix.mul_assoc,
    (isOrthonormalFamily_coarseVec r m n ℓ).transpose_mul_self, Matrix.one_mul]

/-- The crossings of the cables preserve the span of the coarse vectors. -/
theorem preserves_cableBraid (hk : k + 2 ≤ n) :
    Preserves (coarseVec r m n ℓ) (cableBraid r m n ℓ k) := by
  have h := cableBraid_mul_colMatrix (r := r) (m := m) (ℓ := ℓ) hk
  rw [← cgen_eq_gen hk] at h
  exact h

/-- The generators of the coarse face model are unitary. -/
theorem gen_mem_unitaryGroup (hk : k + 2 ≤ n) :
    Face.gen r (Adm r m) (lastBlock r m) n ℓ k ∈ Matrix.unitaryGroup (CPath r m n ℓ) ℂ := by
  rw [← cgen_eq_gen hk]
  exact compress_mem_unitaryGroup (isOrthonormalFamily_coarseVec r m n ℓ)
    (cableBraid_mem_unitaryGroup r m n ℓ k) (preserves_cableBraid hk)

/-- The braid relation between adjacent generators of the coarse face model. -/
theorem gen_braid (hk : k + 3 ≤ n) :
    Face.gen r (Adm r m) (lastBlock r m) n ℓ k * Face.gen r (Adm r m) (lastBlock r m) n ℓ (k + 1) *
        Face.gen r (Adm r m) (lastBlock r m) n ℓ k =
      Face.gen r (Adm r m) (lastBlock r m) n ℓ (k + 1) * Face.gen r (Adm r m) (lastBlock r m) n ℓ k *
        Face.gen r (Adm r m) (lastBlock r m) n ℓ (k + 1) := by
  have h0 : Preserves (coarseVec r m n ℓ) (cableBraid r m n ℓ k) := preserves_cableBraid (by omega)
  have h1 : Preserves (coarseVec r m n ℓ) (cableBraid r m n ℓ (k + 1)) :=
    preserves_cableBraid (by omega)
  rw [← cgen_eq_gen (by omega : k + 2 ≤ n), ← cgen_eq_gen (by omega : k + 1 + 2 ≤ n)]
  unfold cgen
  rw [← compress_mul h1, ← compress_mul h0, ← compress_mul h0, ← compress_mul h1,
    cableBraid_braid hk]

/-- Generators of the coarse face model that are not adjacent commute. -/
theorem gen_comm {k' : ℕ} (hkk : k + 2 ≤ k') (hk : k' + 2 ≤ n) :
    Face.gen r (Adm r m) (lastBlock r m) n ℓ k * Face.gen r (Adm r m) (lastBlock r m) n ℓ k' =
      Face.gen r (Adm r m) (lastBlock r m) n ℓ k' * Face.gen r (Adm r m) (lastBlock r m) n ℓ k := by
  have h0 : Preserves (coarseVec r m n ℓ) (cableBraid r m n ℓ k) := preserves_cableBraid (by omega)
  have h1 : Preserves (coarseVec r m n ℓ) (cableBraid r m n ℓ k') := preserves_cableBraid hk
  rw [← cgen_eq_gen (by omega : k + 2 ≤ n), ← cgen_eq_gen hk]
  unfold cgen
  rw [← compress_mul h1, ← compress_mul h0, cableBraid_comm hkk hk]

/-- There is at most one coarse walk of two cables to a given vertex: it passes through the
vertex `m + 1`. -/
theorem CPath.vertex_one_of_two (c : CPath r m 2 d) : c.vertex 1 = m + 1 := by
  have h : Adm r m (c.vertex 0) (c.vertex 1) := c.adm (j := 0) (by omega)
  obtain ⟨-, -, -, -, h5, h6, -⟩ := h
  rw [c.vertex_zero] at h5 h6
  omega

/-- The crossing of two cables acts on the cable space of two cables by a scalar, an entry of
`lastBlock`. -/
theorem cableBraid_two_mulVec {v : Path r (m * 2) d → ℂ} (hv : v ∈ cableSpace r m 2 d) :
    cableBraid r m 2 d 0 *ᵥ v = lastBlock r m 1 d (m + 1) (m + 1) • v := by
  obtain ⟨u, rfl⟩ := exists_coarse_eq 2 v hv
  rw [cableBraid_mulVec_coarse le_rfl, ← map_smul]
  congr 1
  funext c
  have hsub : ∀ c' : CPath r m 2 d, c' = c := fun c' =>
    CPath.ext_vertex fun j hj => by
      have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl
      · rw [c.vertex_zero, c'.vertex_zero]
      · rw [c.vertex_one_of_two, c'.vertex_one_of_two]
      · rw [c.vertex_last, c'.vertex_last]
  rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single c fun c' hc' => absurd (hsub c') hc',
    Face.gen_apply, if_pos fun _ _ => rfl, c.vertex_zero, c.vertex_last, c.vertex_one_of_two,
    Pi.smul_apply, smul_eq_mul]

end JonesRep.Cable
