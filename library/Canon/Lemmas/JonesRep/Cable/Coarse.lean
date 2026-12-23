import Canon.Lemmas.JonesRep.Cable.Basic
import Canon.Lemmas.JonesRep.Cable.Compress
import Canon.Lemmas.JonesRep.Cable.Face
import Canon.Lemmas.JonesRep.Cable.Segment
import Canon.Lemmas.JonesRep.Cable.TopVector

/-!
# The coarse basis of the cable space

The walks of `m * n` steps of the path model are cut into `n` cables of `m` steps. A *coarse
walk* records the vertices `c 0 = 1, c 1, …, c n = ℓ` at the ends of the cables; every step
`c j → c (j + 1)` is *admissible* (`JonesRep.Cable.Adm`), which says that a walk of `m` steps
joins the two vertices and that no such walk can be moved off the line.

* `JonesRep.Cable.Adm r m a d`: the admissible steps; `JonesRep.Cable.CPath r m n ℓ`: the coarse
  walks, that is the walks `JonesRep.Face.Walk` of the face model on the graph `Adm r m`, with
  `CPath.snoc` and `CPath.init` that add and remove the last step;
* `JonesRep.Cable.segEta`, `JonesRep.Cable.segNorm`: the top vector of the walks of `k` steps
  between two vertices and the square of its norm;
* `JonesRep.Cable.coarseVec r m n ℓ c`: the unit vector of the coarse walk `c`, supported on the
  walks through the vertices of `c`, where it is the product of the factors of
  `JonesRep.etaFactor` over the interior times of the cables;
* `JonesRep.Cable.coarse r m n ℓ`: the isometry from the functions on the coarse walks into the
  functions on the walks, with the coarse vectors as columns;
* `JonesRep.Cable.cgen r m n ℓ k`: the matrix of the crossing of the cables `k` and `k + 1` in
  the coarse vectors;
* `JonesRep.Cable.TopAdm`, `JonesRep.Cable.topVec r m a d`: the unit top vector of two cables
  between the vertices `a` and `d`, in the coordinates of the middle vertex;
* `JonesRep.Cable.segCross`, `JonesRep.Cable.midVec`, `JonesRep.Cable.lastBlock r m a d x y`: the
  crossing of two cables on the walks of `2 m` steps from `a` to `d`, and its matrix in the
  vectors of the middle vertices.

The coarse vectors lie in the cable space (`coarseVec_mem_cableSpace`) and are orthonormal
(`isOrthonormalFamily_coarseVec`); the top vector is a unit vector with nonzero coordinates at
the admissible middle vertices (`sum_topVec_sq`, `topVec_ne_zero`).
-/

namespace JonesRep.Cable

open Matrix

variable {r m n ℓ a d k : ℕ}

/-! ### Admissible steps -/

/-- The step from the vertex `a` to the vertex `d` is admissible for cables of `m` strands: a
walk of `m` steps can join `a` and `d`, and the ends satisfy `m + 2 ≤ a + d` and
`a + d + m + 2 ≤ 2 r`, so that no such walk has a peak over `1` or a valley under `r - 1`. In
terms of fusion: the summand `W d` occurs in `W a ⊗ W (m + 1)`. -/
def Adm (r m a d : ℕ) : Prop :=
  0 < a ∧ 0 < d ∧ (a + d + m) % 2 = 0 ∧ a ≤ d + m ∧ d ≤ a + m ∧ m + 2 ≤ a + d ∧
    a + d + m + 2 ≤ 2 * r

/-- It is decidable whether the step from `a` to `d` is admissible for cables of `m` strands. -/
instance Adm.instDecidable (r m a d : ℕ) : Decidable (Adm r m a d) := by
  unfold Adm
  infer_instance

/-- Admissibility is symmetric: if the step from `a` to `d` is admissible, so is the step from `d`
to `a`. -/
theorem Adm.symm (h : Adm r m a d) : Adm r m d a := by
  unfold Adm at h ⊢
  omega

/-- The first vertex `a` of an admissible step is less than `r`. -/
theorem Adm.lt_left (h : Adm r m a d) : a < r := by
  unfold Adm at h
  omega

/-- The second vertex `d` of an admissible step is less than `r`. -/
theorem Adm.lt_right (h : Adm r m a d) : d < r := by
  unfold Adm at h
  omega

/-- A walk of `m` steps joins the ends of an admissible step. -/
theorem Adm.nonempty_seg (h : Adm r m a d) : Nonempty (Seg r a m d) := by
  unfold Adm at h
  exact Seg.nonempty_of_le h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.2

/-- The ends of a walk of `m` steps make an admissible step when they satisfy the two
inequalities. -/
theorem adm_of_seg (t : Seg r a m d) (h1 : m + 2 ≤ a + d) (h2 : a + d + m + 2 ≤ 2 * r) :
    Adm r m a d := by
  have hp := t.parity
  have hl := t.le_add
  have ha := t.vertex_ne_zero (j := 0) (by omega)
  have hd := t.vertex_ne_zero (j := m) le_rfl
  rw [t.vertex_zero] at ha
  rw [t.vertex_last] at hd
  unfold Adm
  omega

/-! ### The top vector of a segment -/

/-- The product of the factors of the vertices that a walk between two vertices visits strictly
between its ends. -/
noncomputable def segEta (t : Seg r a k d) : ℝ :=
  ∏ j ∈ Finset.Ioo 0 k, etaFactor r (t.vertex j)

/-- The product `segEta t` of the factors of a walk `t` between two vertices is not zero. -/
theorem segEta_ne_zero (t : Seg r a k d) : segEta t ≠ 0 := by
  unfold segEta
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  rw [Finset.mem_Ioo] at hj
  exact etaFactor_ne_zero (t.vertex_ne_zero (by omega)) (t.vertex_lt (by omega))

/-- The sum of the squares of the products of the factors over the walks of `k` steps from `a` to
`d`: the square of the norm of their top vector. -/
noncomputable def segNorm (r a k d : ℕ) : ℝ :=
  ∑ t : Seg r a k d, segEta t ^ 2

/-- The sum of squares `segNorm r a k d` is nonnegative. -/
theorem segNorm_nonneg (r a k d : ℕ) : 0 ≤ segNorm r a k d :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The sum of squares `segNorm r a k d` is positive when there is a walk of `k` steps from `a` to
`d`. -/
theorem segNorm_pos (h : Nonempty (Seg r a k d)) : 0 < segNorm r a k d := by
  obtain ⟨t⟩ := h
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨t, Finset.mem_univ _, sq_pos_iff.2 (segEta_ne_zero t)⟩

/-- The sum of squares `segNorm r a m d` is positive when the step from `a` to `d` is admissible. -/
theorem Adm.segNorm_pos (h : Adm r m a d) : 0 < segNorm r a m d :=
  Cable.segNorm_pos h.nonempty_seg

/-! ### Coarse walks -/

/-- The coarse walks of `n` cables of `m` strands from the vertex `1` to the vertex `ℓ`: the
sequences of `n + 1` vertices with admissible steps, that is the walks of the face model on the
graph `Adm r m`. They index the coarse basis of the cable space; in terms of fusion they are the
fusion paths of `n` copies of `W (m + 1)` with total charge `W ℓ`. -/
abbrev CPath (r m n ℓ : ℕ) : Type :=
  Face.Walk r (Adm r m) n ℓ

namespace CPath

/-- The vertices of a coarse walk are less than `r`: `c.vertex j < r` for `j ≤ n`. -/
theorem vertex_lt (c : CPath r m n ℓ) {j : ℕ} (hj : j ≤ n) : c.vertex j < r := by
  rw [c.vertex_of_lt (by omega)]
  exact (c.1 _).isLt

/-- The steps of a coarse walk are admissible. -/
theorem adm (c : CPath r m n ℓ) {j : ℕ} (hj : j < n) :
    Adm r m (c.vertex j) (c.vertex (j + 1)) :=
  c.adm_vertex hj

/-- Two coarse walks with the same vertices are equal. -/
theorem ext_vertex {c c' : CPath r m n ℓ} (h : ∀ j, j ≤ n → c.vertex j = c'.vertex j) :
    c = c' :=
  Face.Walk.ext_vertex fun j hj => h j (by omega)

/-- The coarse walk with a given vertex function. -/
def ofFun (f : ℕ → ℕ) (h0 : f 0 = 1) (hn : f n = ℓ) (hlt : ∀ j, j ≤ n → f j < r)
    (hadm : ∀ j, j < n → Adm r m (f j) (f (j + 1))) : CPath r m n ℓ :=
  ⟨fun j => ⟨f j, hlt j (by omega)⟩, h0, hn, fun j => hadm j j.isLt⟩

/-- The coarse walk with the vertex function `f` has the vertices of `f`: its vertex number `j` is
`f j` for `j ≤ n`. -/
theorem vertex_ofFun {f : ℕ → ℕ} (h0 : f 0 = 1) (hn : f n = ℓ) (hlt : ∀ j, j ≤ n → f j < r)
    (hadm : ∀ j, j < n → Adm r m (f j) (f (j + 1))) {j : ℕ} (hj : j ≤ n) :
    (ofFun f h0 hn hlt hadm).vertex j = f j := by
  rw [Face.Walk.vertex_of_lt _ (by omega)]
  rfl

/-- A coarse walk without cables ends at the vertex `1`. -/
theorem eq_one_of_zero (c : CPath r m 0 ℓ) : ℓ = 1 := by
  rw [← c.vertex_last, c.vertex_zero]

/-- There is at most one coarse walk without cables to a vertex `ℓ`. -/
instance instSubsingleton (r m ℓ : ℕ) : Subsingleton (CPath r m 0 ℓ) :=
  ⟨fun c c' => ext_vertex fun j hj => by
    obtain rfl : j = 0 := by omega
    rw [c.vertex_zero, c'.vertex_zero]⟩

/-- The coarse walk without cables. -/
def nil (m : ℕ) (hr : 1 < r) : CPath r m 0 1 :=
  ofFun (fun _ => 1) rfl rfl (fun _ _ => hr) fun j hj => absurd hj (Nat.not_lt_zero j)

/-- The coarse walk with one more cable. -/
def snoc (c : CPath r m n a) (h : Adm r m a ℓ) : CPath r m (n + 1) ℓ :=
  ofFun (fun j => if j ≤ n then c.vertex j else ℓ) (by simp [c.vertex_zero]) (by simp)
    (fun j hj => by
      split_ifs with hjn
      · exact c.vertex_lt hjn
      · exact h.lt_right)
    (fun j hj => by
      by_cases hjn : j + 1 ≤ n
      · rw [if_pos (by omega), if_pos hjn]
        exact c.adm (by omega)
      · obtain rfl : j = n := by omega
        rw [if_pos le_rfl, if_neg (by omega), c.vertex_last]
        exact h)

/-- Adding a cable does not change the vertices of a coarse walk: `(c.snoc h).vertex j = c.vertex j`
for `j ≤ n`. -/
theorem vertex_snoc_of_le (c : CPath r m n a) (h : Adm r m a ℓ) {j : ℕ} (hj : j ≤ n) :
    (c.snoc h).vertex j = c.vertex j := by
  rw [snoc, vertex_ofFun _ _ _ _ (by omega), if_pos hj]

/-- The vertex before the added cable of `c.snoc h` is the vertex `a` at which `c` ends. -/
theorem vertex_snoc_self (c : CPath r m n a) (h : Adm r m a ℓ) : (c.snoc h).vertex n = a := by
  rw [vertex_snoc_of_le c h le_rfl, c.vertex_last]

/-- The last step of a coarse walk is admissible. -/
theorem adm_last (c : CPath r m (n + 1) ℓ) : Adm r m (c.vertex n) ℓ := by
  have h := c.adm (j := n) (by omega)
  rwa [c.vertex_last] at h

/-- The coarse walk without its last cable, which ends at the vertex `a`. -/
def init (c : CPath r m (n + 1) ℓ) (a : ℕ) (ha : c.vertex n = a) : CPath r m n a :=
  ofFun c.vertex c.vertex_zero ha (fun j hj => c.vertex_lt (by omega)) fun j hj =>
    c.adm (by omega)

/-- For `j ≤ n`, the vertex number `j` of `c.init a ha`, the coarse walk `c` without its last cable,
is the vertex number `j` of `c`. -/
theorem vertex_init (c : CPath r m (n + 1) ℓ) (a : ℕ) (ha : c.vertex n = a) {j : ℕ}
    (hj : j ≤ n) : (c.init a ha).vertex j = c.vertex j :=
  vertex_ofFun _ _ _ _ hj

/-- Removing the last cable of a coarse walk `c` and adding a cable from the vertex `a` to `ℓ` gives
`c` back. -/
theorem snoc_init (c : CPath r m (n + 1) ℓ) (a : ℕ) (ha : c.vertex n = a) (h : Adm r m a ℓ) :
    (c.init a ha).snoc h = c :=
  ext_vertex fun j hj => by
    by_cases hjn : j ≤ n
    · rw [vertex_snoc_of_le _ _ hjn, vertex_init _ _ _ hjn]
    · obtain rfl : j = n + 1 := by omega
      rw [Face.Walk.vertex_last, Face.Walk.vertex_last]

/-- Adding a cable to a coarse walk `c` and removing it gives `c` back. -/
theorem init_snoc (c : CPath r m n a) (h : Adm r m a ℓ) :
    (c.snoc h).init a (vertex_snoc_self c h) = c :=
  ext_vertex fun j hj => by rw [vertex_init _ _ _ hj, vertex_snoc_of_le c h hj]

/-- Every coarse walk with at least one cable is obtained by adding a cable. -/
theorem exists_eq_snoc (c : CPath r m (n + 1) ℓ) :
    ∃ (a : ℕ) (c' : CPath r m n a) (h : Adm r m a ℓ), c = c'.snoc h :=
  ⟨_, c.init _ rfl, c.adm_last, (c.snoc_init _ rfl c.adm_last).symm⟩

/-- Adding a cable is injective: if `c.snoc h = c'.snoc h`, then `c = c'`. -/
theorem snoc_injective {c c' : CPath r m n a} {h : Adm r m a ℓ} (e : c.snoc h = c'.snoc h) :
    c = c' :=
  ext_vertex fun j hj => by
    rw [← vertex_snoc_of_le c h hj, e, vertex_snoc_of_le c' h hj]

variable {A : Type*} [AddCommMonoid A]

/-- A sum over the coarse walks of `n + 1` cables is a sum over the vertex before the last cable
and the coarse walks of `n` cables to it. -/
theorem sum_eq_sum_snoc (F : CPath r m (n + 1) ℓ → A) :
    ∑ c, F c = ∑ a : Fin r, if h : Adm r m a ℓ then ∑ c : CPath r m n a, F (c.snoc h) else 0 := by
  classical
  have h1 : ∑ c, F c = ∑ a : Fin r, ∑ c : CPath r m (n + 1) ℓ,
      if c.vertex n = (a : ℕ) then F c else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single (⟨c.vertex n, c.vertex_lt (by omega)⟩ : Fin r)]
    · simp
    · intro a _ ha
      rw [if_neg]
      intro h
      exact ha (Fin.ext h.symm)
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [h1]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : Adm r m a ℓ
  · rw [dif_pos h]
    have hinj : Function.Injective fun c : CPath r m n a => c.snoc h := fun c c' e =>
      snoc_injective e
    rw [← Finset.sum_image (f := F) (s := Finset.univ) (g := fun c : CPath r m n a => c.snoc h)
      fun x _ y _ e => hinj e, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hc
      exact ⟨c.init a hc, c.snoc_init a hc h⟩
    · rintro ⟨c', rfl⟩
      exact vertex_snoc_self c' h
  · rw [dif_neg h]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [if_neg]
    intro hc
    exact h (hc ▸ c.adm_last)

end CPath

/-! ### The coarse vectors -/

/-- The interior times of the cables of a walk of `m * n` steps: the times strictly between `0`
and `m * n` that are not multiples of `m`. -/
def interior (m n : ℕ) : Finset ℕ :=
  (Finset.Ioo 0 (m * n)).filter fun t => t % m ≠ 0

/-- A time `t` is in `interior m n` exactly when `0 < t`, `t < m * n` and `t % m ≠ 0`. -/
theorem mem_interior {t : ℕ} : t ∈ interior m n ↔ 0 < t ∧ t < m * n ∧ t % m ≠ 0 := by
  simp [interior, and_assoc]

/-- The interior times of `n + 1` cables are those of `n` cables and those of the last cable. -/
theorem interior_succ (m n : ℕ) :
    interior m (n + 1) =
      interior m n ∪ (Finset.Ioo 0 m).map (addLeftEmbedding (m * n)) := by
  ext t
  simp only [Finset.mem_union, mem_interior, Finset.mem_map, Finset.mem_Ioo,
    addLeftEmbedding_apply]
  have e : m * (n + 1) = m * n + m := Nat.mul_succ m n
  constructor
  · rintro ⟨h0, h1, h2⟩
    rcases lt_trichotomy t (m * n) with h | h | h
    · exact Or.inl ⟨h0, h, h2⟩
    · rw [h, Nat.mul_mod_right] at h2
      exact absurd rfl h2
    · exact Or.inr ⟨t - m * n, ⟨by omega, by omega⟩, by omega⟩
  · rintro (⟨h0, h1, h2⟩ | ⟨s, ⟨hs0, hs1⟩, rfl⟩)
    · exact ⟨h0, by omega, h2⟩
    · refine ⟨by omega, by omega, ?_⟩
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs1]
      omega

/-- The walk `p` passes through the vertices of the coarse walk `c` at the ends of the cables. -/
def Through (c : CPath r m n ℓ) (p : Path r (m * n) ℓ) : Prop :=
  ∀ j, j ≤ n → p.vertex (m * j) = c.vertex j

/-- It is decidable whether a walk passes through the vertices of the coarse walk `c` at the ends of
the cables. -/
instance Through.instDecidablePred (c : CPath r m n ℓ) : DecidablePred (Through c) := fun _ => by
  unfold Through
  infer_instance

/-- The product of the squares of the norms of the top vectors of the cables of a coarse walk. -/
noncomputable def CPath.normSq (c : CPath r m n ℓ) : ℝ :=
  ∏ j ∈ Finset.range n, segNorm r (c.vertex j) m (c.vertex (j + 1))

/-- The product `c.normSq` of a coarse walk `c` is positive. -/
theorem CPath.normSq_pos (c : CPath r m n ℓ) : 0 < c.normSq :=
  Finset.prod_pos fun _ hj => (c.adm (Finset.mem_range.1 hj)).segNorm_pos

/-- Adding a cable from the vertex `a` to the vertex `ℓ` multiplies the product `normSq` of a coarse
walk by `segNorm r a m ℓ`. -/
theorem CPath.normSq_snoc (c : CPath r m n a) (h : Adm r m a ℓ) :
    (c.snoc h).normSq = c.normSq * segNorm r a m ℓ := by
  unfold CPath.normSq
  rw [Finset.prod_range_succ, CPath.vertex_snoc_self, Face.Walk.vertex_last]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [CPath.vertex_snoc_of_le c h (by omega), CPath.vertex_snoc_of_le c h (by omega)]

/-- The unit vector of a coarse walk `c`: it is supported on the walks that pass through the
vertices of `c` at the ends of the cables, and there it is the product of the factors
`JonesRep.etaFactor` of the vertices at the interior times of the cables, divided by its norm.
It is the tensor product of the normalised top vectors of the cables. -/
noncomputable def coarseVec (r m n ℓ : ℕ) (c : CPath r m n ℓ) : Path r (m * n) ℓ → ℝ := fun p =>
  if Through c p then (∏ t ∈ interior m n, etaFactor r (p.vertex t)) / Real.sqrt c.normSq else 0

/-- The matrix of the crossing of the cables `k` and `k + 1` in the coarse vectors. -/
noncomputable def cgen (r m n ℓ k : ℕ) : Matrix (CPath r m n ℓ) (CPath r m n ℓ) ℂ :=
  compress (coarseVec r m n ℓ) (cableBraid r m n ℓ k)

/-- The time after a time that is not the last of its cable is interior to the cable. -/
theorem succ_mod_ne_zero {i : ℕ} (hm : 0 < m) (h : i % m ≠ m - 1) : (i + 1) % m ≠ 0 := by
  have hlt := Nat.mod_lt i hm
  have e : i + 1 = m * (i / m) + (i % m + 1) := by
    have := Nat.div_add_mod i m
    omega
  rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  omega

/-- A walk through a coarse walk has admissible cables. -/
theorem Through.adm_window {c : CPath r m n ℓ} {p : Path r (m * n) ℓ} (hp : Through c p) {q : ℕ}
    (hq : q < n) :
    m + 2 ≤ p.vertex (m * q) + p.vertex (m * q + m) ∧
      p.vertex (m * q) + p.vertex (m * q + m) + m + 2 ≤ 2 * r := by
  have e : m * q + m = m * (q + 1) := (Nat.mul_succ m q).symm
  rw [e, hp q (by omega), hp (q + 1) (by omega)]
  obtain ⟨-, -, -, -, -, h6, h7⟩ := c.adm hq
  omega

/-- The coarse vectors lie in the cable space. -/
theorem coarseVec_mem_cableSpace (c : CPath r m n ℓ) :
    (fun p => (coarseVec r m n ℓ c p : ℂ)) ∈ cableSpace r m n ℓ := by
  rw [mem_cableSpace]
  intro i hi
  by_cases hiN : i < m * n - 1
  · have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp at hiN
      · exact hm
    have hv : (fun p => (coarseVec r m n ℓ c p : ℂ)) =
        ((Real.sqrt c.normSq)⁻¹ : ℂ) • fun p : Path r (m * n) ℓ =>
          if Through c p then ((∏ t ∈ interior m n, etaFactor r (p.vertex t) : ℝ) : ℂ) else 0 := by
      funext p
      simp only [coarseVec, Pi.smul_apply, smul_eq_mul]
      split_ifs
      · push_cast
        rw [div_eq_mul_inv, mul_comm]
      · simp
    rw [hv, Matrix.mulVec_smul, fineTL_of_lt hiN,
      tl_mulVec_indicator_prod_etaFactor (interior m n) (Through c), smul_zero]
    · intro p q hpq
      have key : ∀ j, j ≤ n → p.vertex (m * j) = q.vertex (m * j) := by
        intro j hj
        have hjN : m * j < m * n + 1 := by
          have := Nat.mul_le_mul_left m hj
          omega
        rw [p.vertex_eq hjN, q.vertex_eq hjN, hpq ⟨m * j, hjN⟩ (by simp [mem_interior])]
      constructor
      · intro h j hj
        rw [← key j hj, h j hj]
      · intro h j hj
        rw [key j hj, h j hj]
    · intro p hp j hj hflat
      rw [mem_interior] at hj
      obtain ⟨hj0, hjN, hjm⟩ := hj
      have hd := Nat.div_add_mod j m
      have hlt := Nat.mod_lt j hm
      have hq : j / m < n := by
        by_contra hcon
        have := Nat.mul_le_mul_left m (Nat.le_of_not_lt hcon)
        omega
      have hsk : m * (j / m) + m ≤ m * n := by
        have := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hq)
        rw [Nat.mul_succ] at this
        exact this
      have hw := hp.adm_window hq
      exact ⟨p.two_le_of_window hsk (by omega) (by omega) hflat hw.1,
        p.add_two_le_of_window hsk (by omega) (by omega) hflat hw.2⟩
    · simp only [mem_interior]
      exact ⟨by omega, by omega, succ_mod_ne_zero hm hi⟩
  · rw [fineTL_of_le (by omega), Matrix.zero_mulVec]

/-! ### Adding a cable -/

/-- The number of steps of `n + 1` cables. -/
theorem mul_add_eq (m n : ℕ) : m * n + m = m * (n + 1) :=
  (Nat.mul_succ m n).symm

/-- A walk glued from a walk of `n` cables and a walk of one cable passes through a coarse walk
with one more cable exactly when its first piece passes through the shorter coarse walk. -/
theorem through_snoc_glue (c : CPath r m n a) (h : Adm r m a ℓ) (π : Path r (m * n) a)
    (t : Seg r a m ℓ) : Through (c.snoc h) (π.glue t (mul_add_eq m n)) ↔ Through c π := by
  constructor
  · intro hp j hj
    have h1 := hp j (by omega)
    rwa [Path.vertex_glue_of_le π t _ (Nat.mul_le_mul_left m hj),
      CPath.vertex_snoc_of_le c h hj] at h1
  · intro hp j hj
    by_cases hjn : j ≤ n
    · rw [Path.vertex_glue_of_le π t _ (Nat.mul_le_mul_left m hjn),
        CPath.vertex_snoc_of_le c h hjn]
      exact hp j hjn
    · obtain rfl : j = n + 1 := by omega
      rw [Path.vertex_last, Face.Walk.vertex_last]

/-- The coarse vector of a coarse walk with one more cable vanishes at the walks that are not at
the right vertex before the last cable. -/
theorem coarseVec_snoc_eq_zero (c : CPath r m n a) (h : Adm r m a ℓ)
    (p : Path r (m * (n + 1)) ℓ) (hp : p.vertex (m * n) ≠ a) :
    coarseVec r m (n + 1) ℓ (c.snoc h) p = 0 := by
  unfold coarseVec
  rw [if_neg]
  intro hT
  exact hp ((hT n (by omega)).trans (CPath.vertex_snoc_self c h))

/-- The product of the factors over the interior times of `n + 1` cables of a glued walk. -/
theorem prod_interior_glue (π : Path r (m * n) a) (t : Seg r a m ℓ) :
    ∏ j ∈ interior m (n + 1), etaFactor r ((π.glue t (mul_add_eq m n)).vertex j) =
      (∏ j ∈ interior m n, etaFactor r (π.vertex j)) * segEta t := by
  rw [interior_succ, Finset.prod_union, Finset.prod_map]
  · congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      rw [mem_interior] at hj
      rw [Path.vertex_glue_of_le π t _ (by omega)]
    · refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_Ioo] at hj
      rw [addLeftEmbedding_apply, Path.vertex_glue_add π t _ (by omega)]
  · rw [Finset.disjoint_left]
    intro j hj hj'
    rw [mem_interior] at hj
    rw [Finset.mem_map] at hj'
    obtain ⟨s, hs, rfl⟩ := hj'
    rw [addLeftEmbedding_apply] at hj
    omega

/-- The coarse vector of a coarse walk with one more cable, at a glued walk, is the product of
the coarse vector of the shorter coarse walk and the normalised top vector of the last cable. -/
theorem coarseVec_snoc_glue (c : CPath r m n a) (h : Adm r m a ℓ) (π : Path r (m * n) a)
    (t : Seg r a m ℓ) :
    coarseVec r m (n + 1) ℓ (c.snoc h) (π.glue t (mul_add_eq m n)) =
      coarseVec r m n a c π * (segEta t / Real.sqrt (segNorm r a m ℓ)) := by
  unfold coarseVec
  by_cases hT : Through c π
  · rw [if_pos ((through_snoc_glue c h π t).2 hT), if_pos hT, prod_interior_glue,
      CPath.normSq_snoc, Real.sqrt_mul c.normSq_pos.le]
    field_simp
  · rw [if_neg fun h' => hT ((through_snoc_glue c h π t).1 h'), if_neg hT, zero_mul]

/-! ### Orthonormality -/

/-- The coarse vector of the coarse walk without cables is `1` at the walk without steps. -/
theorem coarseVec_zero (c : CPath r m 0 ℓ) (p : Path r (m * 0) ℓ) : coarseVec r m 0 ℓ c p = 1 := by
  have hI : interior m 0 = ∅ := by
    ext t
    simp [mem_interior]
  have hT : Through c p := by
    intro j hj
    obtain rfl : j = 0 := by omega
    rw [c.vertex_zero]
    exact Seg.vertex_zero (a := 1) p
  unfold coarseVec
  rw [if_pos hT, hI, Finset.prod_empty]
  simp [CPath.normSq]

/-- The coarse vectors are unit vectors. -/
theorem sum_coarseVec_sq : ∀ (n : ℕ) {ℓ : ℕ} (c : CPath r m n ℓ),
    ∑ p, coarseVec r m n ℓ c p ^ 2 = 1
  | 0, ℓ, c => by
    have hℓ := c.eq_one_of_zero
    have hr : 1 < r := by
      have := c.vertex_lt (j := 0) le_rfl
      rwa [c.vertex_zero] at this
    have hcard : Fintype.card (Path r (m * 0) ℓ) = 1 := by
      have := card_path_zero r ℓ
      rwa [if_pos ⟨hℓ, hr⟩] at this
    simp only [coarseVec_zero, one_pow, Finset.sum_const, Finset.card_univ, hcard, one_smul]
  | n + 1, ℓ, c => by
    obtain ⟨a, c, h, rfl⟩ := c.exists_eq_snoc
    rw [Path.sum_eq_sum_glue_of_forall (mul_add_eq m n) a _ fun p hp => by
      rw [coarseVec_snoc_eq_zero c h p hp, zero_pow two_ne_zero]]
    simp only [coarseVec_snoc_glue, mul_pow]
    rw [← Finset.sum_mul_sum, sum_coarseVec_sq n c, one_mul]
    simp only [div_pow, Real.sq_sqrt (segNorm_nonneg r a m ℓ)]
    rw [← Finset.sum_div]
    exact div_self h.segNorm_pos.ne'

/-- The coarse vectors are orthonormal. -/
theorem isOrthonormalFamily_coarseVec (r m n ℓ : ℕ) :
    IsOrthonormalFamily (coarseVec r m n ℓ) := by
  intro c c'
  by_cases hcc : c = c'
  · subst hcc
    rw [if_pos rfl, ← sum_coarseVec_sq n c]
    exact Finset.sum_congr rfl fun p _ => (sq _).symm
  · rw [if_neg hcc]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hT : Through c p
    · have hT' : ¬ Through c' p := fun hT' =>
        hcc (CPath.ext_vertex fun j hj => by rw [← hT j hj, hT' j hj])
      simp [coarseVec, hT']
    · simp [coarseVec, hT]

/-! ### The coarse isometry -/

/-- The linear map that sends the coordinates of a vector in the coarse vectors to the vector:
an isometry of the functions on the coarse walks onto the cable space. -/
noncomputable def coarse (r m n ℓ : ℕ) : (CPath r m n ℓ → ℂ) →ₗ[ℂ] (Path r (m * n) ℓ → ℂ) :=
  Matrix.mulVecLin (colMatrix (coarseVec r m n ℓ))

/-- The value at a walk `p` of the image of `v` under `coarse r m n ℓ` is the sum over the coarse
walks `c` of `v c` times the coordinate `coarseVec r m n ℓ c p`. -/
theorem coarse_apply (v : CPath r m n ℓ → ℂ) (p : Path r (m * n) ℓ) :
    coarse r m n ℓ v p = ∑ c, v c * (coarseVec r m n ℓ c p : ℂ) :=
  colMatrix_mulVec _ v p

/-- The coordinates of a vector are recovered from its image. -/
theorem transpose_mulVec_coarse (v : CPath r m n ℓ → ℂ) :
    (colMatrix (coarseVec r m n ℓ))ᵀ *ᵥ coarse r m n ℓ v = v :=
  (isOrthonormalFamily_coarseVec r m n ℓ).transpose_mulVec_colMatrix_mulVec v

/-- The linear map `coarse r m n ℓ` is injective. -/
theorem coarse_injective (r m n ℓ : ℕ) : Function.Injective (coarse r m n ℓ) := fun v w h => by
  rw [← transpose_mulVec_coarse v, h, transpose_mulVec_coarse]

/-- The image of the coarse isometry lies in the cable space. -/
theorem coarse_mem_cableSpace (v : CPath r m n ℓ → ℂ) : coarse r m n ℓ v ∈ cableSpace r m n ℓ := by
  have h : coarse r m n ℓ v = ∑ c, v c • fun p => (coarseVec r m n ℓ c p : ℂ) := by
    funext p
    rw [coarse_apply, Finset.sum_apply]
    rfl
  rw [h]
  exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (coarseVec_mem_cableSpace c)

/-- The image of the coarse isometry of `n + 1` cables at a glued walk: the image of the coarse
isometry of `n` cables at the first piece times the normalised top vector of the last cable at
the second piece, when the last cable is admissible. -/
theorem coarse_glue (v : CPath r m (n + 1) ℓ → ℂ) (π : Path r (m * n) a) (t : Seg r a m ℓ) :
    coarse r m (n + 1) ℓ v (π.glue t (mul_add_eq m n)) =
      if h : Adm r m a ℓ then
        coarse r m n a (fun c => v (c.snoc h)) π * ((segEta t / Real.sqrt (segNorm r a m ℓ) : ℝ) : ℂ)
      else 0 := by
  rw [coarse_apply, CPath.sum_eq_sum_snoc]
  have ha : a < r := by
    have := Seg.vertex_lt (a := 1) π (j := m * n) le_rfl
    rwa [Seg.vertex_last (a := 1) π] at this
  rw [Finset.sum_eq_single (⟨a, ha⟩ : Fin r)]
  · by_cases h : Adm r m a ℓ
    · rw [dif_pos h, dif_pos h, coarse_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [coarseVec_snoc_glue]
      push_cast
      ring
    · rw [dif_neg h, dif_neg h]
  · intro b _ hb
    by_cases h : Adm r m b ℓ
    · rw [dif_pos h]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [coarseVec_snoc_eq_zero c h _ (by
        rw [Path.vertex_glue_mid]
        intro e
        exact hb (Fin.ext e.symm))]
      simp
    · rw [dif_neg h]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ### The top vectors of two cables -/

/-- The pair of vertices `a`, `d` is joined by walks of `2 m` steps none of which can be moved
off the line: the top channel `W (2 m + 1)` occurs between `W a` and `W d`. -/
def TopAdm (r m a d : ℕ) : Prop :=
  0 < a ∧ 0 < d ∧ (a + d) % 2 = 0 ∧ a ≤ d + 2 * m ∧ d ≤ a + 2 * m ∧ 2 * m + 2 ≤ a + d ∧
    a + d + 2 * m + 2 ≤ 2 * r

/-- It is decidable whether `TopAdm r m a d` holds. -/
instance TopAdm.instDecidable (r m a d : ℕ) : Decidable (TopAdm r m a d) := by
  unfold TopAdm
  infer_instance

/-- The coordinate at the middle vertex `x` of the top vector of two cables between the vertices
`a` and `d`, before normalisation. -/
noncomputable def topRaw (r m a d x : ℕ) : ℝ :=
  if Adm r m a x ∧ Adm r m x d then
    etaFactor r x * Real.sqrt (segNorm r a m x * segNorm r x m d)
  else 0

/-- The coordinate at the middle vertex `x` of the unit top vector of two cables between the
vertices `a` and `d`; zero unless `TopAdm r m a d` and `x` is an admissible middle vertex. -/
noncomputable def topVec (r m a d x : ℕ) : ℝ :=
  if TopAdm r m a d then
    topRaw r m a d x / Real.sqrt (∑ y ∈ Finset.range r, topRaw r m a d y ^ 2)
  else 0

/-- The coordinate `topRaw r m a d x` is not zero when the steps from `a` to `x` and from `x` to `d`
are admissible. -/
theorem topRaw_ne_zero {x : ℕ} (h1 : Adm r m a x) (h2 : Adm r m x d) : topRaw r m a d x ≠ 0 := by
  unfold topRaw
  rw [if_pos ⟨h1, h2⟩]
  exact mul_ne_zero (etaFactor_ne_zero h1.2.1.ne' h1.lt_right)
    (Real.sqrt_pos.2 (mul_pos h1.segNorm_pos h2.segNorm_pos)).ne'

/-- Under `TopAdm` there is an admissible middle vertex. -/
theorem TopAdm.exists_adm (h : TopAdm r m a d) : ∃ x, Adm r m a x ∧ Adm r m x d := by
  unfold TopAdm at h
  refine ⟨if a ≤ d then a + m else d + m, ?_⟩
  unfold Adm
  split_ifs <;> omega

/-- Under `TopAdm r m a d`, the squares of the coordinates `topRaw r m a d y` with `y < r` have a
positive sum. -/
theorem sum_topRaw_sq_pos (h : TopAdm r m a d) : 0 < ∑ y ∈ Finset.range r, topRaw r m a d y ^ 2 := by
  obtain ⟨x, h1, h2⟩ := h.exists_adm
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨x, Finset.mem_range.2 h1.lt_right, sq_pos_iff.2 (topRaw_ne_zero h1 h2)⟩

/-- Under `TopAdm r m a d`, the coordinate `topVec r m a d x` is not zero when the steps from `a` to
`x` and from `x` to `d` are admissible. -/
theorem topVec_ne_zero {x : ℕ} (h : TopAdm r m a d) (h1 : Adm r m a x) (h2 : Adm r m x d) :
    topVec r m a d x ≠ 0 := by
  unfold topVec
  rw [if_pos h]
  exact div_ne_zero (topRaw_ne_zero h1 h2) (Real.sqrt_pos.2 (sum_topRaw_sq_pos h)).ne'

/-- The coordinate `topVec r m a d x` is zero unless `TopAdm r m a d` holds and the steps from `a`
to `x` and from `x` to `d` are admissible. -/
theorem topVec_eq_zero {x : ℕ} (h : ¬ (TopAdm r m a d ∧ Adm r m a x ∧ Adm r m x d)) :
    topVec r m a d x = 0 := by
  unfold topVec
  by_cases hT : TopAdm r m a d
  · rw [if_pos hT]
    unfold topRaw
    rw [if_neg fun h' => h ⟨hT, h'⟩, zero_div]
  · rw [if_neg hT]

/-- The top vector is a unit vector. -/
theorem sum_topVec_sq (h : TopAdm r m a d) : ∑ x ∈ Finset.range r, topVec r m a d x ^ 2 = 1 := by
  unfold topVec
  simp only [if_pos h, div_pow, Real.sq_sqrt (sum_topRaw_sq_pos h).le]
  rw [← Finset.sum_div]
  exact div_self (sum_topRaw_sq_pos h).ne'

/-! ### The crossing of two cables between two vertices -/

/-- The product `D_0 * D_1 * ⋯ * D_{a - 1}` of the descending products
`D_j = s (j + b - 1) * ⋯ * s j` in a monoid: the shape of the crossing of a cable of `a` strands
with a cable of `b` strands (`ArtinFamily.blockProd` for families that need not be
invertible). -/
def crossProd {M : Type*} [Monoid M] (s : ℕ → M) (a b : ℕ) : M :=
  ((List.range a).map fun j => ((List.range' j b).reverse.map s).prod).prod

/-- The braid matrices `A E_i + A⁻¹` of the walks of `k` steps between two vertices. -/
noncomputable def segGen (r a k d i : ℕ) : Matrix (Seg r a k d) (Seg r a k d) ℂ :=
  kauffmanA r • segTL r a k d i + (kauffmanA r)⁻¹ • (1 : Matrix _ _ ℂ)

/-- The crossing of two cables of `m` strands on the walks of `2 m` steps from `a` to `d`. -/
noncomputable def segCross (r m a d : ℕ) : Matrix (Seg r a (m + m) d) (Seg r a (m + m) d) ℂ :=
  crossProd (segGen r a (m + m) d) m m

/-- The unit vector on the walks of `2 m` steps from `a` to `d` of the middle vertex `x`: it is
supported on the walks through `x` after `m` steps, where it is the product of the factors of
the vertices at the other interior times, divided by its norm. -/
noncomputable def midVec (r m a d x : ℕ) : Seg r a (m + m) d → ℝ := fun t =>
  if t.vertex m = x then
    (∏ j ∈ (Finset.Ioo 0 (m + m)).erase m, etaFactor r (t.vertex j)) /
      Real.sqrt (segNorm r a m x * segNorm r x m d)
  else 0

/-- The entry `B a d x y` of the matrix of the crossing of two cables between the vertices `a`
and `d`, from the middle vertex `y` to the middle vertex `x`: the matrix of `segCross` in the
vectors `midVec`. These are the local matrices of the coarse model as a face model. -/
noncomputable def lastBlock (r m a d x y : ℕ) : ℂ :=
  ∑ t, ∑ t', (midVec r m a d x t : ℂ) * segCross r m a d t t' * (midVec r m a d y t' : ℂ)

end JonesRep.Cable
