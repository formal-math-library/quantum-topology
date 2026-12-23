import Canon.Lemmas.Graph.SmallNorm.Models
import Canon.PrincipalGraph.Norm
import Canon.Lemmas.Matrix.FinsuppOpNorm

/-!
# Rigidity of the graphs with a positive superharmonic vector at norm two

If a graph of norm at most two contains a finite graph `B` with a positive vector `x` such that
`2 x ≤ B x`, then it is equal to `B`; if its norm is less than two it contains no such graph.

* `SmallNormGraph.NormLE A c`: the adjacency numbers satisfy the `ℓ²` bound `c` on finitely
  supported vectors.
* `SmallNormGraph.iso_of_superharmonic`: the rigidity.
* `SmallNormGraph.not_normLE_of_superharmonic`: the obstruction below two.
* `SmallNormGraph.not_normLE_of_ray`: no ray below two.
-/

open scoped ENNReal

namespace SmallNormGraph

variable {V : Type*} {A : V → V → ℕ}

/-- The `ℓ²` bound `c` for adjacency numbers on finitely supported vectors, by finite sums. -/
def NormLE (A : V → V → ℕ) (c : ℝ) : Prop :=
  ∀ (s t : Finset V) (x : V → ℝ),
    ∑ w ∈ t, (∑ v ∈ s, (A w v : ℝ) * x v) ^ 2 ≤ c ^ 2 * ∑ v ∈ s, x v ^ 2

/-- The norm of a pointed graph is at most `c` exactly when the finite sums obey the bound. -/
theorem graphNorm_le_iff (G : PointedGraph V) {c : ℝ} (hc : 0 ≤ c) :
    G.graphNorm ≤ ENNReal.ofReal c ↔ NormLE G.adj c :=
  FinsuppOpNorm.le_ofReal_iff (fun v w => (G.adj v w : ℝ)) G.graphNorm rfl hc

/-- A graph of norm less than `2` obeys a bound less than `2`. -/
theorem exists_normLE_of_graphNorm_lt (G : PointedGraph V) (h : G.graphNorm < 2) :
    ∃ c, 0 ≤ c ∧ c < 2 ∧ NormLE G.adj c := by
  have htop : G.graphNorm ≠ ⊤ := ne_top_of_lt h
  refine ⟨G.graphNorm.toReal, ENNReal.toReal_nonneg, ?_, ?_⟩
  · have := (ENNReal.toReal_lt_toReal htop (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).2 h
    simpa using this
  · exact (graphNorm_le_iff G ENNReal.toReal_nonneg).1 (ENNReal.ofReal_toReal htop).ge

/-- A larger bound follows from a smaller one. -/
theorem NormLE.mono {c d : ℝ} (h : NormLE A c) (hc : 0 ≤ c) (hcd : c ≤ d) : NormLE A d :=
  fun s t x => (h s t x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc hcd 2)
    (Finset.sum_nonneg fun v _ => sq_nonneg (x v)))

/-- The squared bound read on the image of a finite index type under an injection. -/
theorem NormLE.sum_image {c : ℝ} (h : NormLE A c) {W : Type*} [Fintype W] (f : W ↪ V)
    (x : W → ℝ) (u : Finset V) :
    ∑ w ∈ u, (∑ b, (A w (f b) : ℝ) * x b) ^ 2 ≤ c ^ 2 * ∑ b, x b ^ 2 := by
  have := h (Finset.univ.map f) u (Function.extend f x 0)
  simpa [Finset.sum_map, f.injective.extend_apply] using this

/-- Below `2`, no finite subgraph has a positive vector `x` with `2 x ≤ B x`. -/
theorem not_normLE_of_superharmonic {W : Type*} [Fintype W] [Nonempty W] (B : W → W → ℕ)
    (x : W → ℝ) (hx : ∀ a, 0 < x a) (hBx : ∀ a, 2 * x a ≤ ∑ b, (B a b : ℝ) * x b)
    (f : W ↪ V) (hle : ∀ a b, B a b ≤ A (f a) (f b)) {c : ℝ} (hc : 0 ≤ c) (hc2 : c < 2) :
    ¬ NormLE A c := by
  intro h
  have h1 := h.sum_image f x (Finset.univ.map f)
  rw [Finset.sum_map] at h1
  have hpos : 0 < ∑ b, x b ^ 2 :=
    Finset.sum_pos (fun b _ => pow_pos (hx b) 2) Finset.univ_nonempty
  have h2 : ∑ a, (2 * x a) ^ 2 ≤ ∑ a, (∑ b, (A (f a) (f b) : ℝ) * x b) ^ 2 :=
    Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (by linarith [hx a])
      ((hBx a).trans (Finset.sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hle a b)) (hx b).le)) 2
  have h3 : ∑ a, (2 * x a) ^ 2 = 4 * ∑ a, x a ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  have h4 : c ^ 2 < 4 := by nlinarith
  nlinarith

/-- **Rigidity at norm two.** A connected graph of norm at most `2` that contains a finite graph
`B` with a positive vector `x` such that `2 x ≤ B x` is equal to `B`. -/
theorem iso_of_superharmonic (symm : ∀ v w, A v w = A w v) (conn : (support A).Connected)
    (hN : NormLE A 2) {W : Type*} [Fintype W] [Nonempty W] (B : W → W → ℕ) (x : W → ℝ)
    (hx : ∀ a, 0 < x a) (hBx : ∀ a, 2 * x a ≤ ∑ b, (B a b : ℝ) * x b)
    (f : W ↪ V) (hle : ∀ a b, B a b ≤ A (f a) (f b)) : Iso A B := by
  classical
  set y : V → ℝ := fun v => ∑ b, (A v (f b) : ℝ) * x b with hy
  have hBy : ∀ a, ∑ b, (B a b : ℝ) * x b ≤ y (f a) := fun a =>
    Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hle a b)) (hx b).le
  have hsq : ∀ a, 4 * x a ^ 2 ≤ y (f a) ^ 2 := fun a => by
    have := (hBx a).trans (hBy a)
    nlinarith [hx a]
  have hbound : ∀ u : Finset V, ∑ v ∈ u, y v ^ 2 ≤ 4 * ∑ a, x a ^ 2 := fun u => by
    have := hN.sum_image f x u
    norm_num at this
    exact this
  have heq : ∀ a, y (f a) ^ 2 = 4 * x a ^ 2 := by
    have h1 : ∑ a, y (f a) ^ 2 ≤ ∑ a, 4 * x a ^ 2 := by
      rw [← Finset.mul_sum]
      have := hbound (Finset.univ.map f)
      rwa [Finset.sum_map] at this
    exact fun a => ((Finset.sum_eq_sum_iff_of_le fun a _ => hsq a).1
      (le_antisymm (Finset.sum_le_sum fun a _ => hsq a) h1) a (Finset.mem_univ a)).symm
  have hAB : ∀ a b, A (f a) (f b) = B a b := fun a b => by
    have h1 : y (f a) = 2 * x a := by
      have := (hBx a).trans (hBy a)
      nlinarith [hx a, heq a]
    have h2 : ∑ b, ((A (f a) (f b) : ℝ) - B a b) * x b = 0 := by
      have h3 := le_antisymm (h1 ▸ hBy a) (hBx a)
      simp only [sub_mul, Finset.sum_sub_distrib]
      change y (f a) - _ = 0
      linarith
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
      mul_nonneg (sub_nonneg.2 (Nat.cast_le.2 (hle a b))) (hx b).le).1 h2 b (Finset.mem_univ b)
    have h5 := (mul_eq_zero.1 h4).resolve_right (hx b).ne'
    exact_mod_cast sub_eq_zero.1 h5
  have hclosed : ∀ a v, A v (f a) ≠ 0 → v ∈ Set.range f := fun a v hva => by
    by_contra hv
    have hnot : v ∉ Finset.univ.map f := by simpa using hv
    have h1 := hbound (insert v (Finset.univ.map f))
    rw [Finset.sum_insert hnot, Finset.sum_map, Finset.sum_congr rfl fun a _ => heq a,
      ← Finset.mul_sum] at h1
    have h2 : 0 < y v := Finset.sum_pos' (fun b _ => mul_nonneg (Nat.cast_nonneg _) (hx b).le)
      ⟨a, Finset.mem_univ a, mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hva)) (hx a)⟩
    nlinarith [pow_pos h2 2]
  have hreach : ∀ {u v : V}, (support A).Walk u v → u ∈ Set.range f → v ∈ Set.range f := by
    intro u v p
    induction p with
    | nil => exact id
    | @cons u u' v hadj q ih =>
      rintro ⟨a, rfl⟩
      refine ih (hclosed a _ ?_)
      rcases ((SimpleGraph.fromRel_adj _ _ _).1 hadj).2 with h | h
      · rwa [symm]
      · exact h
  have hsurj : Function.Surjective f := fun v =>
    hreach (conn (f (Classical.arbitrary W)) v).some ⟨_, rfl⟩
  exact ⟨Equiv.ofBijective f ⟨f.injective, hsurj⟩, hAB⟩

/-- Below `2`, a graph has no ray: no injective sequence of successively joined vertices. -/
theorem not_normLE_of_ray (g : ℕ ↪ V)
    (hg : ∀ i, A (g i) (g (i + 1)) ≠ 0 ∧ A (g (i + 1)) (g i) ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (hc2 : c < 2) : ¬ NormLE A c := by
  classical
  intro h
  have h4 : c ^ 2 < 4 := by nlinarith
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * c ^ 2 / (4 - c ^ 2))
  rw [div_lt_iff₀ (by linarith)] at hn
  set f : Fin (n + 2) ↪ V :=
    ⟨fun i => g i, fun i j hij => Fin.ext (g.injective hij)⟩ with hf
  set p : Fin n ↪ V :=
    ⟨fun i => g (i + 1), fun i j hij => Fin.ext (by simpa using g.injective hij)⟩ with hp
  have h1 := h.sum_image f (fun _ => 1) (Finset.univ.map p)
  rw [Finset.sum_map] at h1
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at h1
  have h2 : ∀ i : Fin n, (2 : ℝ) ≤ ∑ b, (A (p i) (f b) : ℝ) := fun i => by
    let a : Fin (n + 2) := ⟨i, by omega⟩
    let b : Fin (n + 2) := ⟨i + 2, by omega⟩
    have hab : a ≠ b := fun h => by simp [a, b, Fin.ext_iff] at h
    have h3 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun b => (A (p i) (f b) : ℝ))
      (Finset.subset_univ {a, b}) fun _ _ _ => Nat.cast_nonneg _
    rw [Finset.sum_pair hab] at h3
    have ha : (1 : ℝ) ≤ A (p i) (f a) := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (hg i).2)
    have hb : (1 : ℝ) ≤ A (p i) (f b) := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (hg (i + 1)).1)
    linarith
  have h5 : ∑ _i : Fin n, (4 : ℝ) ≤ ∑ i : Fin n, (∑ b, (A (p i) (f b) : ℝ)) ^ 2 :=
    Finset.sum_le_sum fun i _ => by nlinarith [h2 i]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
  push_cast at h1 hn
  nlinarith

end SmallNormGraph
