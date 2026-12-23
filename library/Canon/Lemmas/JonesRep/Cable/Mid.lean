import Canon.Lemmas.JonesRep.Cable.Coarse

/-!
# The last two cables of a coarse walk

A walk of `m * (n + 2)` steps is glued from a walk of `m * n` steps and a walk of `2 m` steps,
the last two cables. The coarse vector of a coarse walk with two more cables is then the product
of the coarse vector of the shorter coarse walk and the vector `JonesRep.Cable.midVec` of the
middle vertex of the last two cables (`coarseVec_snoc_snoc_glue`); these vectors are orthonormal
(`sum_midVec_mul_midVec`), and the coarse isometry at a glued walk is a sum over the middle
vertices (`coarse_glue_two`).
-/

namespace JonesRep.Cable

open Matrix

variable {r m n ℓ a d : ℕ}

/-- The number of steps of `n + 2` cables. -/
theorem mul_add_add_eq (m n : ℕ) : m * n + (m + m) = m * (n + 2) := by
  ring

/-! ### The vectors of the middle vertices -/

/-- The vector of a middle vertex vanishes at the walks that do not pass through it. -/
theorem midVec_of_ne {x : ℕ} (t : Seg r a (m + m) d) (h : t.vertex m ≠ x) :
    midVec r m a d x t = 0 :=
  if_neg h

/-- The interior times of two cables other than the middle time are those of the first cable
and those of the second. -/
theorem Ioo_erase_eq (m : ℕ) :
    (Finset.Ioo 0 (m + m)).erase m = Finset.Ioo 0 m ∪ (Finset.Ioo 0 m).map (addLeftEmbedding m) := by
  ext j
  simp only [Finset.mem_erase, Finset.mem_Ioo, Finset.mem_union, Finset.mem_map,
    addLeftEmbedding_apply]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rcases Nat.lt_or_ge j m with h | h
    · exact Or.inl ⟨h2, h⟩
    · exact Or.inr ⟨j - m, ⟨by omega, by omega⟩, by omega⟩
  · rintro (⟨h1, h2⟩ | ⟨s, ⟨h1, h2⟩, rfl⟩)
    · exact ⟨by omega, h1, by omega⟩
    · exact ⟨by omega, by omega, by omega⟩

/-- The vector of the middle vertex at a walk joined from two walks of `m` steps. -/
theorem midVec_append {x : ℕ} (u : Seg r a m x) (s : Seg r x m d) :
    midVec r m a d x (u.append s) =
      segEta u * segEta s / Real.sqrt (segNorm r a m x * segNorm r x m d) := by
  unfold midVec
  rw [if_pos (Seg.vertex_append_mid u s), Ioo_erase_eq, Finset.prod_union, Finset.prod_map]
  · congr 2
    · refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_Ioo] at hj
      rw [Seg.vertex_append_of_le u s (by omega)]
    · refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_Ioo] at hj
      rw [addLeftEmbedding_apply, Seg.vertex_append_add u s (by omega)]
  · rw [Finset.disjoint_left]
    intro j hj hj'
    rw [Finset.mem_Ioo] at hj
    rw [Finset.mem_map] at hj'
    obtain ⟨s', hs', rfl⟩ := hj'
    rw [addLeftEmbedding_apply] at hj
    omega

/-- The vectors of the admissible middle vertices are orthonormal. -/
theorem sum_midVec_mul_midVec {x y : ℕ} (hx1 : Adm r m a x) (hx2 : Adm r m x d) :
    ∑ t, midVec r m a d x t * midVec r m a d y t = if x = y then 1 else 0 := by
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl, Seg.sum_eq_sum_append_of_forall x _ fun t ht => by
      rw [midVec_of_ne t ht, zero_mul]]
    simp only [midVec_append]
    have h1 := hx1.segNorm_pos
    have h2 := hx2.segNorm_pos
    have e : ∀ (u : Seg r a m x) (s : Seg r x m d),
        segEta u * segEta s / Real.sqrt (segNorm r a m x * segNorm r x m d) *
            (segEta u * segEta s / Real.sqrt (segNorm r a m x * segNorm r x m d)) =
          segEta u ^ 2 * (segEta s ^ 2 / (segNorm r a m x * segNorm r x m d)) := by
      intro u s
      rw [div_mul_div_comm, Real.mul_self_sqrt (mul_pos h1 h2).le]
      ring
    simp only [e]
    rw [← Finset.sum_mul_sum, ← Finset.sum_div]
    unfold segNorm at h1 h2 ⊢
    field_simp
  · rw [if_neg hxy]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases ht : t.vertex m = x
    · rw [midVec_of_ne (x := y) t (by rw [ht]; exact hxy), mul_zero]
    · rw [midVec_of_ne t ht, zero_mul]

/-! ### Gluing two cables -/

/-- Gluing two cables one after the other is gluing the joined walk. -/
theorem glue_glue {x : ℕ} (π : Path r (m * n) a) (u : Seg r a m x) (s : Seg r x m ℓ) :
    (π.glue u (mul_add_eq m n)).glue s (mul_add_eq m (n + 1)) =
      π.glue (u.append s) (mul_add_add_eq m n) := by
  have e1 : m * (n + 1) = m * n + m := Nat.mul_succ m n
  have e2 : m * (n + 1 + 1) = m * n + m + m := by rw [Nat.mul_succ, Nat.mul_succ]
  apply Path.ext_vertex
  intro j hj
  by_cases h1 : j ≤ m * n
  · rw [Path.vertex_glue_of_le _ _ _ (by omega), Path.vertex_glue_of_le _ _ _ h1,
      Path.vertex_glue_of_le _ _ _ h1]
  · by_cases h2 : j ≤ m * (n + 1)
    · rw [Path.vertex_glue_of_le _ _ _ h2, Path.vertex_glue_of_ge _ _ _ (by omega) h2,
        Path.vertex_glue_of_ge _ _ _ (by omega) (by omega), Seg.vertex_append_of_le u s (by omega)]
    · rw [Path.vertex_glue_of_ge _ _ _ (by omega) (by omega),
        Path.vertex_glue_of_ge _ _ _ (by omega) (by omega),
        Seg.vertex_append_of_ge u s (by omega) (by omega)]
      congr 1
      omega

/-- The coarse vector of a coarse walk with two more cables, at a glued walk, is the product of
the coarse vector of the shorter coarse walk and the vector of the middle vertex. -/
theorem coarseVec_snoc_snoc_glue (c : CPath r m n a) {x : ℕ} (h1 : Adm r m a x)
    (h2 : Adm r m x ℓ) (π : Path r (m * n) a) (t : Seg r a (m + m) ℓ) :
    coarseVec r m (n + 2) ℓ ((c.snoc h1).snoc h2) (π.glue t (mul_add_add_eq m n)) =
      coarseVec r m n a c π * midVec r m a ℓ x t := by
  by_cases ht : t.vertex m = x
  · have e := Seg.append_take_drop t x ht
    rw [← e, ← glue_glue, coarseVec_snoc_glue, coarseVec_snoc_glue, midVec_append,
      Real.sqrt_mul h1.segNorm_pos.le]
    ring
  · rw [midVec_of_ne t ht, mul_zero]
    unfold coarseVec
    rw [if_neg]
    intro hT
    have h3 := hT (n + 1) (by omega)
    have e1 : m * (n + 1) = m * n + m := Nat.mul_succ m n
    have e2 : m * (n + 2) = m * n + m + m := by rw [Nat.mul_succ, Nat.mul_succ]
    rw [Path.vertex_glue_of_ge _ _ _ (by omega) (by omega), CPath.vertex_snoc_self] at h3
    apply ht
    rw [← h3]
    congr 1
    omega

/-- The coarse vector of a coarse walk with two more cables vanishes at the walks that are not
at the right vertex before the last two cables. -/
theorem coarseVec_snoc_snoc_eq_zero (c : CPath r m n a) {x : ℕ} (h1 : Adm r m a x)
    (h2 : Adm r m x ℓ) (p : Path r (m * (n + 2)) ℓ) (hp : p.vertex (m * n) ≠ a) :
    coarseVec r m (n + 2) ℓ ((c.snoc h1).snoc h2) p = 0 := by
  unfold coarseVec
  rw [if_neg]
  intro hT
  have h3 := hT n (by omega)
  rw [CPath.vertex_snoc_of_le _ h2 (by omega), CPath.vertex_snoc_self] at h3
  exact hp h3

/-- The image of the coarse isometry of `n + 2` cables at a glued walk: a sum over the
admissible middle vertices of the last two cables. -/
theorem coarse_glue_two (v : CPath r m (n + 2) ℓ → ℂ) (π : Path r (m * n) a)
    (t : Seg r a (m + m) ℓ) :
    coarse r m (n + 2) ℓ v (π.glue t (mul_add_add_eq m n)) =
      ∑ x : Fin r, if h : Adm r m a x ∧ Adm r m x ℓ then
        coarse r m n a (fun c => v ((c.snoc h.1).snoc h.2)) π * (midVec r m a ℓ x t : ℂ)
      else 0 := by
  have ha : a < r := by
    have := Seg.vertex_lt (a := 1) π (j := m * n) le_rfl
    rwa [Seg.vertex_last (a := 1) π] at this
  rw [coarse_apply, CPath.sum_eq_sum_snoc]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx2 : Adm r m x ℓ
  · rw [dif_pos hx2]
    have hsum : ∀ F : CPath r m (n + 1) x → ℂ, ∑ c', F c' =
        ∑ b : Fin r, if h : Adm r m b x then ∑ c' : CPath r m n b, F (c'.snoc h) else 0 :=
      fun F => CPath.sum_eq_sum_snoc F
    rw [hsum, Finset.sum_eq_single (⟨a, ha⟩ : Fin r)]
    · by_cases hx1 : Adm r m a x
      · rw [dif_pos hx1, dif_pos ⟨hx1, hx2⟩, coarse_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [coarseVec_snoc_snoc_glue]
        push_cast
        ring
      · rw [dif_neg hx1, dif_neg fun h => hx1 h.1]
    · intro b _ hb
      by_cases hb' : Adm r m b x
      · rw [dif_pos hb']
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [coarseVec_snoc_snoc_eq_zero c hb' hx2 _ (by
          rw [Path.vertex_glue_mid]
          intro e
          exact hb (Fin.ext e.symm))]
        simp
      · rw [dif_neg hb']
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [dif_neg hx2, dif_neg fun h => hx2 h.2]

end JonesRep.Cable
