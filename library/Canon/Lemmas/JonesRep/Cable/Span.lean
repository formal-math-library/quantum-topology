import Canon.Lemmas.JonesRep.Cable.Coarse
import Canon.Lemmas.JonesRep.Cable.LastGen

/-!
# The coarse vectors span the cable space

The cable space of `n` cables of `m` strands is the image of the coarse isometry
`JonesRep.Cable.coarse`: every vector killed by the Temperley–Lieb matrices inside the cables is
a combination of the coarse vectors (`JonesRep.Cable.exists_coarse_eq`). With
`JonesRep.Cable.coarse_mem_cableSpace` the cable space is the range of the coarse isometry
(`JonesRep.Cable.range_coarse`).

The proof is an induction on the number of cables. A vector of the cable space of `n + 1` cables
is killed by the Temperley–Lieb matrices of the last cable; so it vanishes at the walks whose
last cable is not admissible, and on the walks with a given beginning it is a multiple of the
top vector of the last cable. The coefficient, as a function of the beginning, lies in the cable
space of `n` cables.
-/

namespace JonesRep.Cable

open Matrix

variable {r m n ℓ a : ℕ}

/-- The product of the factors over the last cable of a glued walk is the product of the factors
of the last piece. -/
theorem eta_glue (π : Path r (m * n) a) (t : Seg r a m ℓ) :
    eta r (m * n) m (π.glue t (mul_add_eq m n)) = segEta t := by
  unfold eta segEta
  have e : Finset.Ioo (m * n) (m * n + m) =
      (Finset.Ioo 0 m).map (addLeftEmbedding (m * n)) := by
    rw [Finset.map_add_left_Ioo, Nat.add_zero]
  rw [e, Finset.prod_map]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Finset.mem_Ioo] at hj
  rw [addLeftEmbedding_apply, Path.vertex_glue_add π t _ (by omega)]

/-- The restriction of a vector of the cable space of `n + 1` cables to the walks with a given
last cable lies in the cable space of `n` cables. -/
theorem glue_last_mem_cableSpace {v : Path r (m * (n + 1)) ℓ → ℂ}
    (hv : v ∈ cableSpace r m (n + 1) ℓ) (t : Seg r a m ℓ) :
    (fun π : Path r (m * n) a => v (π.glue t (mul_add_eq m n))) ∈ cableSpace r m n a := by
  rw [mem_cableSpace] at hv ⊢
  intro i hi
  rcases Nat.lt_or_ge (i + 1) (m * n) with hlt | hge
  · funext π
    rw [← fineTL_mulVec_glue (mul_add_eq m n) hlt v π t, hv i hi]
    rfl
  · rw [fineTL_of_le (by omega), Matrix.zero_mulVec]

/-- A vector of the cable space of `n + 1` cables is killed by the Temperley–Lieb matrices of
the last cable. -/
theorem tl_last_mulVec_eq_zero {v : Path r (m * (n + 1)) ℓ → ℂ}
    (hv : v ∈ cableSpace r m (n + 1) ℓ) (i : Fin (m * (n + 1) - 1)) (h1 : m * n ≤ (i : ℕ))
    (h2 : (i : ℕ) + 2 ≤ m * n + m) :
    (tl r (m * (n + 1)) ℓ i).map Complex.ofReal *ᵥ v = 0 := by
  have h := (mem_cableSpace.1 hv) i (by
    have e : (i : ℕ) = m * n + ((i : ℕ) - m * n) := by omega
    rw [e]
    exact mod_ne_of_lt n (by omega))
  rwa [fineTL_of_lt i.isLt] at h

/-- A vector of the cable space of `n + 1` cables vanishes at the walks whose last cable is not
admissible. -/
theorem eq_zero_of_not_adm {v : Path r (m * (n + 1)) ℓ → ℂ} (hv : v ∈ cableSpace r m (n + 1) ℓ)
    (π : Path r (m * n) a) (t : Seg r a m ℓ) (hA : ¬ Adm r m a ℓ) :
    v (π.glue t (mul_add_eq m n)) = 0 := by
  refine eq_zero_of_not_admissible v (mul_add_eq m n).le (tl_last_mulVec_eq_zero hv) _ ?_
  rw [Path.vertex_glue_mid, mul_add_eq, Path.vertex_last]
  rcases Nat.lt_or_ge (a + ℓ) (m + 2) with h | h
  · exact Or.inl h
  · rcases Nat.lt_or_ge (2 * r) (a + ℓ + m + 2) with h' | h'
    · exact Or.inr h'
    · exact absurd (adm_of_seg t h h') hA

/-- On the walks with a given beginning and an admissible last cable, a vector of the cable
space of `n + 1` cables is proportional to the top vector of the last cable. -/
theorem mul_segEta_eq_mul_segEta {v : Path r (m * (n + 1)) ℓ → ℂ}
    (hv : v ∈ cableSpace r m (n + 1) ℓ) (π : Path r (m * n) a) (t t' : Seg r a m ℓ)
    (hA : Adm r m a ℓ) :
    v (π.glue t (mul_add_eq m n)) * (segEta t' : ℂ) =
      v (π.glue t' (mul_add_eq m n)) * (segEta t : ℂ) := by
  have h := mul_eta_eq_mul_eta v (mul_add_eq m n).le (tl_last_mulVec_eq_zero hv)
    (π.glue t (mul_add_eq m n)) (π.glue t' (mul_add_eq m n)) (fun j hj => by
      apply Fin.ext
      rw [← (π.glue t (mul_add_eq m n)).vertex_eq j.isLt,
        ← (π.glue t' (mul_add_eq m n)).vertex_eq j.isLt]
      rcases hj with hj | hj
      · rw [Path.vertex_glue_of_le π t _ hj, Path.vertex_glue_of_le π t' _ hj]
      · have hjl : (j : ℕ) = m * (n + 1) := by
          have := j.isLt
          have := mul_add_eq m n
          omega
        rw [hjl, Path.vertex_last, Path.vertex_last]) (by
      rw [Path.vertex_glue_mid, mul_add_eq, Path.vertex_last]
      exact hA.2.2.2.2.2.1)
  rwa [eta_glue, eta_glue] at h

/-- Every vector of the cable space is the image of a function on the coarse walks under the
coarse isometry. -/
theorem exists_coarse_eq : ∀ (n : ℕ) {ℓ : ℕ} (v : Path r (m * n) ℓ → ℂ),
    v ∈ cableSpace r m n ℓ → ∃ w : CPath r m n ℓ → ℂ, coarse r m n ℓ w = v
  | 0, ℓ, v, _ => by
    by_cases hne : Nonempty (Path r (m * 0) ℓ)
    · obtain ⟨p₀⟩ := hne
      have hcard := card_path_zero r ℓ
      have hcond : ℓ = 1 ∧ 1 < r := by
        by_contra hcon
        rw [if_neg hcon] at hcard
        exact (Fintype.card_eq_zero_iff.1 hcard).false p₀
      rw [if_pos hcond] at hcard
      have hsub : Subsingleton (Path r (m * 0) ℓ) :=
        Fintype.card_le_one_iff_subsingleton.1 hcard.le
      obtain ⟨rfl, hr⟩ := hcond
      refine ⟨fun _ => v p₀, funext fun p => ?_⟩
      rw [coarse_apply, Fintype.sum_subsingleton _ (CPath.nil m hr), coarseVec_zero,
        Complex.ofReal_one, mul_one, Subsingleton.elim p p₀]
    · exact ⟨0, funext fun p => (hne ⟨p⟩).elim⟩
  | n + 1, ℓ, v, hv => by
    have key : ∀ (a : ℕ) (_ : Adm r m a ℓ), ∃ u : CPath r m n a → ℂ,
        ∀ (π : Path r (m * n) a) (t : Seg r a m ℓ),
          coarse r m n a u π * ((segEta t / Real.sqrt (segNorm r a m ℓ) : ℝ) : ℂ) =
            v (π.glue t (mul_add_eq m n)) := by
      intro a hA
      obtain ⟨t₀⟩ := hA.nonempty_seg
      obtain ⟨u, hu⟩ := exists_coarse_eq n
        (((Real.sqrt (segNorm r a m ℓ) / segEta t₀ : ℝ) : ℂ) •
          fun π : Path r (m * n) a => v (π.glue t₀ (mul_add_eq m n)))
        (Submodule.smul_mem _ _ (glue_last_mem_cableSpace hv t₀))
      refine ⟨u, fun π t => ?_⟩
      have h0 : (segEta t₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (segEta_ne_zero t₀)
      have hN : ((Real.sqrt (segNorm r a m ℓ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hA.segNorm_pos).ne'
      have hP := mul_segEta_eq_mul_segEta hv π t₀ t hA
      rw [hu, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
      linear_combination hP
    choose u hu using key
    refine ⟨fun c => u (c.vertex n) c.adm_last (c.init (c.vertex n) rfl), funext fun p => ?_⟩
    have hw : ∀ (c : CPath r m (n + 1) ℓ) (a : ℕ) (ha : c.vertex n = a) (hA : Adm r m a ℓ),
        u (c.vertex n) c.adm_last (c.init (c.vertex n) rfl) = u a hA (c.init a ha) := by
      intro c a ha hA
      subst ha
      rfl
    rw [← Path.glue_take_drop p (mul_add_eq m n) (p.vertex (m * n)) rfl, coarse_glue]
    by_cases hA : Adm r m (p.vertex (m * n)) ℓ
    · rw [dif_pos hA]
      have e : (fun c : CPath r m n (p.vertex (m * n)) =>
          u ((c.snoc hA).vertex n) (c.snoc hA).adm_last
            ((c.snoc hA).init ((c.snoc hA).vertex n) rfl)) = u (p.vertex (m * n)) hA := by
        funext c
        rw [hw (c.snoc hA) _ (CPath.vertex_snoc_self c hA) hA, CPath.init_snoc]
      rw [e]
      exact hu _ hA _ _
    · rw [dif_neg hA]
      exact (eq_zero_of_not_adm hv _ _ hA).symm

/-- The cable space is the range of the coarse isometry. -/
theorem range_coarse (r m n ℓ : ℕ) : LinearMap.range (coarse r m n ℓ) = cableSpace r m n ℓ :=
  le_antisymm (fun _ ⟨w, hw⟩ => hw ▸ coarse_mem_cableSpace w)
    fun v hv => exists_coarse_eq n v hv

end JonesRep.Cable
