import Canon.Lemmas.JonesRep.Cable.TopKernel

/-!
# The coarse model of three cables

The coarse walks of three cables to a vertex `ℓ` pass through `m + 1` after the first cable, so
they are determined by their vertex after two cables: the channel of the first two cables.

* `CPath.vertex_one_of_pos`, `CPath.eq_of_vertex_two_eq`, `CPath.adm_vertex_two`: these facts.
* `CPath.channel`: the channel index `j` of a coarse walk of three cables, for which the vertex
  after two cables is `2 m + 1 - 2 j`.
* `gen_zero_eq_diagonal_of_three`: the first generator of a face model on the graph `Adm r m`
  is diagonal on the walks of three cables.
* `topGen_one_mulVec_topVec`: the vector with the coordinates `topVec r m (m + 1) ℓ (c 2)` is
  fixed by the projector on the top vectors of the last two cables.

If the crossing of two cables acts on the cable spaces of two cables by the scalars `μ j`
(the hypothesis `H2` of `JonesRep.Cable.cableBraid_zero_mulVec_apply`), then

* `gen_zero_eq_diagonal_of_scalars`: the first generator of the coarse model of three cables is
  the diagonal matrix with the entries `μ j` at the walks with the channel `2 m + 1 - 2 j`;
* `gen_one_mulVec_topVec`: the vector of the top vector is an eigenvector of the second
  generator for the scalar `μ 0`.
-/

namespace JonesRep.Cable

open Matrix

variable {r m n ℓ : ℕ}

/-- A coarse walk passes through the vertex `m + 1` after the first cable. -/
theorem CPath.vertex_one_of_pos (hn : 0 < n) (c : CPath r m n ℓ) : c.vertex 1 = m + 1 := by
  have h : Adm r m (c.vertex 0) (c.vertex 1) := c.adm (j := 0) hn
  obtain ⟨-, -, -, -, h5, h6, -⟩ := h
  rw [c.vertex_zero] at h5 h6
  omega

/-- A coarse walk of three cables is determined by its vertex after two cables. -/
theorem CPath.eq_of_vertex_two_eq {c c' : CPath r m 3 ℓ} (h : c.vertex 2 = c'.vertex 2) :
    c = c' :=
  CPath.ext_vertex fun j hj => by
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj' with rfl | rfl | rfl | rfl
    · rw [c.vertex_zero, c'.vertex_zero]
    · rw [c.vertex_one_of_pos (by omega), c'.vertex_one_of_pos (by omega)]
    · exact h
    · rw [c.vertex_last, c'.vertex_last]

/-- The vertex of a coarse walk of three cables after two cables is admissible after `m + 1`
and before the end. -/
theorem CPath.adm_vertex_two (c : CPath r m 3 ℓ) :
    Adm r m (m + 1) (c.vertex 2) ∧ Adm r m (c.vertex 2) ℓ := by
  have h1 : Adm r m (c.vertex 1) (c.vertex 2) := c.adm (j := 1) (by omega)
  have h2 : Adm r m (c.vertex 2) (c.vertex 3) := c.adm (j := 2) (by omega)
  rw [c.vertex_one_of_pos (by omega)] at h1
  rw [c.vertex_last] at h2
  exact ⟨h1, h2⟩

/-- The first generator of a face model on the graph `Adm r m` is diagonal on the coarse walks
of three cables; its entries are the local matrices between the vertex `1` and the vertex after
two cables. -/
theorem gen_zero_eq_diagonal_of_three (B : ℕ → ℕ → ℕ → ℕ → ℂ) :
    Face.gen r (Adm r m) B 3 ℓ 0 =
      diagonal fun c : CPath r m 3 ℓ => B 1 (c.vertex 2) (m + 1) (m + 1) := by
  ext c c'
  by_cases h : c = c'
  · subst h
    rw [diagonal_apply_eq, Face.gen_apply, if_pos fun _ _ => rfl]
    show B (c.vertex 0) (c.vertex 2) (c.vertex 1) (c.vertex 1) = _
    rw [Face.Walk.vertex_zero, CPath.vertex_one_of_pos (by omega) c]
  · rw [diagonal_apply_ne _ h, Face.gen_apply, if_neg]
    intro hag
    exact h (CPath.eq_of_vertex_two_eq ((CPath.agree_iff c c' (0 + 1)).1 hag 2 (by omega)
      (by omega)))

/-- Two coarse walks of three cables agree away from the vertex after two cables. -/
theorem CPath.agree_two (c c' : CPath r m 3 ℓ) :
    ∀ j : Fin (3 + 1), (j : ℕ) ≠ 1 + 1 → c.1 j = c'.1 j := by
  refine (CPath.agree_iff c c' (1 + 1)).2 fun j hj hjs => ?_
  have hj' : j = 0 ∨ j = 1 ∨ j = 3 := by omega
  rcases hj' with rfl | rfl | rfl
  · rw [c.vertex_zero, c'.vertex_zero]
  · rw [c.vertex_one_of_pos (by omega), c'.vertex_one_of_pos (by omega)]
  · rw [c.vertex_last, c'.vertex_last]

/-- On the coarse walks of three cables, the vector whose coordinates are those of the top
vector of the last two cables, between the vertices `m + 1` and `ℓ`, is fixed by the projector
on the top vectors. -/
theorem topGen_one_mulVec_topVec (hT : TopAdm r m (m + 1) ℓ) :
    topGen r m 3 ℓ 1 *ᵥ (fun c : CPath r m 3 ℓ => ((topVec r m (m + 1) ℓ (c.vertex 2) : ℝ) : ℂ)) =
      fun c : CPath r m 3 ℓ => ((topVec r m (m + 1) ℓ (c.vertex 2) : ℝ) : ℂ) := by
  funext c
  have hT' : TopAdm r m (c.vertex 1) (c.vertex (1 + 2)) := by
    rw [c.vertex_one_of_pos (by omega), c.vertex_last]
    exact hT
  have hsum := sum_topVec_sq_of_agree (k := 1) (by omega) c hT'
  rw [c.vertex_one_of_pos (by omega), c.vertex_last] at hsum
  rw [mulVec, dotProduct]
  have hterm : ∀ c' : CPath r m 3 ℓ,
      topGen r m 3 ℓ 1 c c' * ((topVec r m (m + 1) ℓ (c'.vertex 2) : ℝ) : ℂ) =
        ((topVec r m (m + 1) ℓ (c.vertex 2) *
          (if ∀ j : Fin (3 + 1), (j : ℕ) ≠ 1 + 1 → c.1 j = c'.1 j then
            topVec r m (m + 1) ℓ (c'.vertex (1 + 1)) ^ 2 else 0) : ℝ) : ℂ) := by
    intro c'
    rw [topGen_apply, if_pos (c.agree_two c'), if_pos (c.agree_two c'),
      c'.vertex_one_of_pos (by omega), c'.vertex_last]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun c' _ => hterm c', ← Complex.ofReal_sum, ← Finset.mul_sum, hsum,
    mul_one]

variable {μ : ℕ → ℂ}

/-- The channel index of a coarse walk of three cables: the number `j ≤ m` for which the vertex
after two cables is `2 m + 1 - 2 j`, so that `0` is the top channel. -/
def CPath.channel (c : CPath r m 3 ℓ) : ℕ :=
  (2 * m + 1 - c.vertex 2) / 2

theorem CPath.channel_le (c : CPath r m 3 ℓ) : c.channel ≤ m := by
  unfold CPath.channel
  omega

/-- The vertex of a coarse walk of three cables after two cables in terms of its channel
index. -/
theorem CPath.vertex_two_eq (c : CPath r m 3 ℓ) : c.vertex 2 = 2 * m + 1 - 2 * c.channel := by
  obtain ⟨-, -, h3, -, h5, -, -⟩ := c.adm_vertex_two.1
  unfold CPath.channel
  omega

/-- A coarse walk of three cables is determined by its channel index. -/
theorem CPath.eq_of_channel_eq {c c' : CPath r m 3 ℓ} (h : c.channel = c'.channel) : c = c' :=
  CPath.eq_of_vertex_two_eq (by rw [c.vertex_two_eq, c'.vertex_two_eq, h])

/-- The channel of a coarse walk of three cables to `ℓ` is admissible after `m + 1` and before
`ℓ`. -/
theorem CPath.adm_channel (c : CPath r m 3 ℓ) :
    Adm r m (m + 1) (2 * m + 1 - 2 * c.channel) ∧ Adm r m (2 * m + 1 - 2 * c.channel) ℓ := by
  rw [← c.vertex_two_eq]
  exact c.adm_vertex_two

/-- If the crossing of two cables acts on the cable space of two cables to the vertex
`2 m + 1 - 2 j` by the scalar `μ j`, and this cable space is not zero, then `μ j` is the entry
of the local matrix of the coarse model between the vertices `1` and `2 m + 1 - 2 j`. -/
theorem lastBlock_one_eq_of_scalars
    (H2 : ∀ j, j ≤ m → ∀ w ∈ cableSpace r m 2 (2 * m + 1 - 2 * j),
      cableBraid r m 2 (2 * m + 1 - 2 * j) 0 *ᵥ w = μ j • w)
    {j : ℕ} (hj : j ≤ m) (c₀ : CPath r m 2 (2 * m + 1 - 2 * j)) :
    lastBlock r m 1 (2 * m + 1 - 2 * j) (m + 1) (m + 1) = μ j := by
  have hv := coarse_mem_cableSpace (r := r) (m := m) (n := 2) (ℓ := 2 * m + 1 - 2 * j)
    (Pi.single c₀ 1)
  have hne : coarse r m 2 (2 * m + 1 - 2 * j) (Pi.single c₀ 1) ≠ 0 := by
    intro h0
    have h1 := coarse_injective r m 2 (2 * m + 1 - 2 * j) (h0.trans (map_zero _).symm)
    have h2 := congrFun h1 c₀
    rw [Pi.single_eq_same, Pi.zero_apply] at h2
    exact one_ne_zero h2
  have h1 := cableBraid_two_mulVec hv
  rw [H2 j hj _ hv] at h1
  by_contra hcon
  have h2 : (μ j - lastBlock r m 1 (2 * m + 1 - 2 * j) (m + 1) (m + 1)) •
      coarse r m 2 (2 * m + 1 - 2 * j) (Pi.single c₀ 1) = 0 := by
    rw [sub_smul, h1, sub_self]
  exact hne ((smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (Ne.symm hcon)))

/-- **The first generator at three cables.** If the crossing of two cables acts on the cable
spaces of two cables by the scalars `μ j`, the first generator of the coarse model of three
cables is the diagonal matrix with the entry `μ j` at the coarse walks with the channel index
`j`. -/
theorem gen_zero_eq_diagonal_of_scalars
    (H2 : ∀ j, j ≤ m → ∀ w ∈ cableSpace r m 2 (2 * m + 1 - 2 * j),
      cableBraid r m 2 (2 * m + 1 - 2 * j) 0 *ᵥ w = μ j • w) :
    Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 0 =
      diagonal fun c : CPath r m 3 ℓ => μ c.channel := by
  rw [gen_zero_eq_diagonal_of_three]
  congr 1
  funext c
  have h3 := lastBlock_one_eq_of_scalars H2 c.channel_le (c.init _ c.vertex_two_eq)
  rw [← c.vertex_two_eq] at h3
  exact h3

/-- **The top vector at three cables.** Let the crossing of two cables act on the cable spaces
of two cables by the scalars `μ j`, with `μ 0 = A^{-m²}` different from the other `μ j`. If the
top channel occurs between the vertices `m + 1` and `ℓ`, then the vector with the coordinates
`topVec r m (m + 1) ℓ (c 2)` is an eigenvector for the scalar `μ 0` of the second generator of
the coarse model of three cables. -/
theorem gen_one_mulVec_topVec
    (H2 : ∀ j, j ≤ m → ∀ w ∈ cableSpace r m 2 (2 * m + 1 - 2 * j),
      cableBraid r m 2 (2 * m + 1 - 2 * j) 0 *ᵥ w = μ j • w)
    (hm : 0 < m) (hμ0 : μ 0 = (kauffmanA r)⁻¹ ^ (m * m)) (hμ : ∀ j, 0 < j → j ≤ m → μ j ≠ μ 0)
    (hT : TopAdm r m (m + 1) ℓ) :
    Face.gen r (Adm r m) (lastBlock r m) 3 ℓ 1 *ᵥ
        (fun c : CPath r m 3 ℓ => ((topVec r m (m + 1) ℓ (c.vertex 2) : ℝ) : ℂ)) =
      μ 0 • fun c : CPath r m 3 ℓ => ((topVec r m (m + 1) ℓ (c.vertex 2) : ℝ) : ℂ) := by
  rw [mulVec_eq_smul_iff_of_intertwining H2 hm hμ0 hμ (by omega : 1 + 2 ≤ 3) (coarse r m 3 ℓ)
    (coarse_injective r m 3 ℓ) coarse_mem_cableSpace (cableBraid_mulVec_coarse (by omega)),
    fineTL_mulVec_coarse_eq_zero_iff hm (by omega)]
  exact topGen_one_mulVec_topVec hT

end JonesRep.Cable
