/-
The subtree on which a class of elements up to common powers lives.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.FibreTree

/-!
# Where a class of elements lives on a tree

A group acts on a tree; nothing is asked of the stabilisers of the edges.  A class of elements up to
common powers lives at a vertex `v` when `v` lies between its translates by a member of the class
and by the inverse.  If a member fixes a vertex, these are the vertices fixed by members of the
class.  Otherwise they form a line, along which every member is a translation.  In both cases they
form a subtree that is not empty.  So functions of the classes are glued from functions at the
vertices.

## Main definitions

* `UniversalPairing.IsLine`: lines in a graph.
* `UniversalPairing.PowerClass.LivesAt`: the vertices at which a class lives.

## Main results

* `UniversalPairing.PowerClass.exists_isLine`: the line of a class whose members fix no vertex.
* `UniversalPairing.PowerClass.LivesAt.of_between`: the vertices at which a class lives form a
  subtree.
* `UniversalPairing.existsUnique_glue`: functions glued along subtrees.
-/

open SimpleGraph MulAction Function Canon.TreeSplitting LowDimensionalTopology.Splitting

namespace UniversalPairing

variable {G V : Type*} [Group G] [MulAction G V] {T : SimpleGraph V}

/-- Two neighbours of a vertex of a tree are at distance two. -/
theorem dist_eq_add_of_adj (hT : T.IsTree) {r s t : V} (hs : T.Adj r s) (ht : T.Adj r t)
    (hst : s ≠ t) : T.dist s t = T.dist s r + T.dist r t := by
  rw [dist_comm (u := s) (v := r)]
  by_contra hne
  obtain ⟨x, -, h1, h2⟩ := exists_adj_of_dist_ne hT hne
  rw [dist_eq_one_iff_adj.2 hs, Nat.add_eq_right] at h1
  rw [dist_eq_one_iff_adj.2 ht, Nat.add_eq_right] at h2
  exact hst ((hT.connected.dist_eq_zero_iff.1 h1).symm.trans (hT.connected.dist_eq_zero_iff.1 h2))

/-- **A line** in a graph: vertices numbered by the integers, as far apart as their numbers. -/
def IsLine (T : SimpleGraph V) (γ : ℤ → V) : Prop :=
  ∀ i j, T.dist (γ i) (γ j) = (i - j).natAbs

namespace IsLine

variable {γ : ℤ → V}

theorem injective (hγ : IsLine T γ) : Injective γ := fun i j e => by
  have := hγ i j
  rw [e, dist_self] at this
  omega

/-- What lies between two vertices of a line is on the line. -/
theorem mem_range_of_between (hT : T.IsTree) (hγ : IsLine T γ) {i j : ℤ} {y : V}
    (hy : Between T (γ i) (γ j) y) : y ∈ Set.range γ := by
  have e : T.dist (γ i) y + T.dist y (γ j) = T.dist (γ i) (γ j) := hy
  rw [hγ i j] at e
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℤ, (i - k).natAbs = T.dist (γ i) y ∧
      (i - k).natAbs + (k - j).natAbs = (i - j).natAbs := by
    rcases le_total i j with h | h
    · exact ⟨i + T.dist (γ i) y, by omega, by omega⟩
    · exact ⟨i - T.dist (γ i) y, by omega, by omega⟩
  refine ⟨k, Between.eq_of_dist_eq hT (p := γ i) (q := γ j) ?_ hy ?_⟩
  · show _ + _ = _
    rw [hγ, hγ, hγ, hk']
  · rw [hγ, hk]

/-- What maps a line to itself is a motion of the numbers. -/
theorem exists_smul_eq (hT : T.IsTree) (hadj : PreservesAdj G T) (hγ : IsLine T γ) {g : G}
    (hg : ∀ i, g • γ i ∈ Set.range γ) :
    ∃ ε s : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ i, g • γ i = γ (ε * i + s) := by
  choose σ hσ using hg
  have hd : ∀ i j, (σ i - σ j).natAbs = (i - j).natAbs := fun i j => by
    rw [← hγ, hσ, hσ, Canon.TreePotential.dist_smul hT hadj, hγ]
  have h01 := hd 1 0
  have key : ∀ i, (σ 1 = σ 0 + 1 → σ i = i + σ 0) ∧ (σ 1 = σ 0 - 1 → σ i = -i + σ 0) := fun i => by
    have h0 := hd i 0
    have h1 := hd i 1
    constructor <;> intro _ <;> omega
  rcases (by omega : σ 1 = σ 0 + 1 ∨ σ 1 = σ 0 - 1) with h | h
  · exact ⟨1, σ 0, .inl rfl, fun i => by rw [← hσ, (key i).1 h, one_mul]⟩
  · exact ⟨-1, σ 0, .inr rfl, fun i => by rw [← hσ, (key i).2 h, neg_one_mul]⟩

/-- The powers of a translation. -/
theorem zpow_smul {h : G} {l : ℤ} (hl : ∀ i, h • γ i = γ (i + l)) (m i : ℤ) :
    h ^ m • γ i = γ (i + m * l) := by
  induction m using Int.induction_on generalizing i with
  | zero => simp
  | succ n ih => rw [zpow_add_one, mul_smul, hl, ih, add_mul, one_mul, add_right_comm, add_assoc]
  | pred n ih =>
    have := hl (i - l)
    rw [sub_add_cancel] at this
    rw [zpow_sub_one, mul_smul, ← this, inv_smul_smul, ih]
    congr 1
    ring

end IsLine

section Axis

variable (hT : T.IsTree) (hadj : PreservesAdj G T) {h : G}
include hT hadj

/-- **The axis.**  An element without a power that fixes a vertex is a translation of a line. -/
theorem exists_isLine (hper : ∀ x : V, ∀ m : ℤ, m ≠ 0 → h ^ m • x ≠ x) :
    ∃ γ, IsLine T γ ∧ ∃ l : ℤ, l ≠ 0 ∧ ∀ i, h • γ i = γ (i + l) := by
  classical
  have hdist : ∀ (g : G) x y, T.dist (g • x) (g • y) = T.dist x y := fun g x y =>
    Canon.TreePotential.dist_smul hT hadj g x y
  obtain ⟨v₀⟩ := hT.connected.nonempty
  have hex : ∃ l, ∃ x : V, T.dist x (h • x) = l := ⟨_, v₀, rfl⟩
  obtain ⟨u, hu⟩ := Nat.find_spec hex
  have hmin : ∀ x, T.dist u (h • u) ≤ T.dist x (h • x) := fun x =>
    hu.trans_le (Nat.find_min' hex ⟨x, rfl⟩)
  have hfree : ∀ x : V, h • h • x ≠ x := fun x hx =>
    hper x 2 (by norm_num) (by rw [zpow_two, mul_smul]; exact hx)
  set l := T.dist u (h • u)
  have hl : 0 < l := hT.connected.pos_dist_of_ne fun e => hfree u (by rw [← e, ← e])
  have hline : ∀ {m n : ℤ}, m ≤ n → (T.dist (h ^ m • u) (h ^ n • u) : ℤ) = (n - m) * l :=
    fun {m n} hmn => by
      obtain ⟨k, rfl⟩ := Int.le.dest hmn
      rw [zpow_add, mul_smul, hdist, zpow_natCast, dist_pow_smul hT hadj hmin hfree k]
      push_cast
      ring
  -- the vertex with the number `i`, seen on a long segment
  let P : ℕ → ℤ → V → Prop := fun N i y =>
    (T.dist (h ^ (-N : ℤ) • u) y : ℤ) = N * l + i ∧ (T.dist y (h ^ (N : ℤ) • u) : ℤ) = N * l - i
  have hP : ∀ {N i y}, P N i y → Between T (h ^ (-N : ℤ) • u) (h ^ (N : ℤ) • u) y :=
    fun {N i y} hy => by
      have e := hline (m := -N) (n := N) (by omega)
      have e' : ((T.dist (h ^ (-N : ℤ) • u) y + T.dist y (h ^ (N : ℤ) • u) : ℕ) : ℤ) =
        T.dist (h ^ (-N : ℤ) • u) (h ^ (N : ℤ) • u) := by
          rw [e]
          push_cast
          linarith [hy.1, hy.2]
      exact_mod_cast e'
  -- longer segments
  have hmono : ∀ {N N' : ℕ} {i y} (k : ℤ), k.natAbs + N ≤ N' → P N i y →
      P N' (i + k * l) (h ^ k • y) := fun {N N' i y} k hN hy => by
    have h1 := hT.connected.dist_triangle (u := h ^ (-N' : ℤ) • u) (v := h ^ k • h ^ (-N : ℤ) • u)
      (w := h ^ k • y)
    have h2 := hT.connected.dist_triangle (u := h ^ k • y) (v := h ^ k • h ^ (N : ℤ) • u)
      (w := h ^ (N' : ℤ) • u)
    have h3 := hT.connected.dist_triangle (u := h ^ (-N' : ℤ) • u) (v := h ^ k • y)
      (w := h ^ (N' : ℤ) • u)
    rw [hdist, smul_smul, ← zpow_add] at h1 h2
    have e1 := hline (m := -N') (n := k + -N) (by omega)
    have e2 := hline (m := k + N) (n := N') (by omega)
    have e3 := hline (m := -N') (n := N') (by omega)
    have h4 := hy.1
    have h5 := hy.2
    zify at h1 h2 h3
    rw [e1, h4] at h1
    rw [e2, h5] at h2
    rw [e3] at h3
    constructor <;> linarith
  have hex' : ∀ (i : ℤ) (N : ℕ), i.natAbs = N → ∃ y, P N i y := fun i N hi => by
    have e := hline (m := -N) (n := N) (by omega)
    have hN : (N : ℤ) ≤ N * l := le_mul_of_one_le_right (by omega) (by omega)
    have h0 : 0 ≤ (N : ℤ) * l + i := by omega
    obtain ⟨y, hy, hyd⟩ := exists_between hT (h ^ (-N : ℤ) • u) (h ^ (N : ℤ) • u)
      (i := (N * l + i : ℤ).toNat) (by
        zify
        rw [e, Int.toNat_of_nonneg h0]
        linarith [(by omega : i ≤ N)])
    have e' : T.dist _ y + T.dist y _ = T.dist _ _ := hy
    zify at e' hyd
    rw [e] at e'
    rw [Int.toNat_of_nonneg h0] at hyd
    exact ⟨y, hyd, by linarith⟩
  choose γ hγ using fun i => hex' i _ rfl
  have hγ' : ∀ {i : ℤ} {N : ℕ}, i.natAbs ≤ N → P N i (γ i) := fun {i N} hi => by
    simpa using hmono 0 (by simpa using hi) (hγ i)
  have hle : ∀ i j, i ≤ j → T.dist (γ i) (γ j) = (i - j).natAbs := fun i j hij => by
    have hi := hγ' (le_max_left i.natAbs j.natAbs)
    have hj := hγ' (le_max_right i.natAbs j.natAbs)
    rw [(hP hi).dist_eq hT (hP hj) (Int.ofNat_le.1 (by rw [hi.1, hj.1]; linarith))]
    have := hi.1
    have := hj.1
    omega
  refine ⟨γ, fun i j => ?_, l, by omega, fun i => ?_⟩
  · rcases le_total i j with hij | hij
    · exact hle i j hij
    · rw [dist_comm, hle j i hij]
      omega
  · have h1 := hmono (N' := 1 + i.natAbs + (i + l).natAbs) 1 (by omega) (hγ i)
    have h2 := hγ' (i := i + l) (N := 1 + i.natAbs + (i + l).natAbs) (by omega)
    rw [zpow_one, one_mul] at h1
    exact (hP h1).eq_of_dist_eq hT (hP h2) (Int.ofNat_inj.1 (h1.1.trans h2.1.symm))

/-- A vertex between its translates by an element and by the inverse is moved along a line. -/
theorem dist_pow_smul_of_between {v : V} (hv : Between T (h⁻¹ • v) (h • v) v) (n : ℕ) :
    T.dist v (h ^ n • v) = n * T.dist v (h • v) := by
  have hdist : ∀ (g : G) x y, T.dist (g • x) (g • y) = T.dist x y := fun g x y =>
    Canon.TreePotential.dist_smul hT hadj g x y
  rcases eq_or_ne (T.dist v (h • v)) 0 with h0 | h0
  · have hv' : h ^ n ∈ stabilizer G v :=
      pow_mem (mem_stabilizer_iff.2 (hT.connected.dist_eq_zero_iff.1 h0).symm) n
    rw [h0, mul_zero, mem_stabilizer_iff.1 hv', dist_self]
  have hstep : ∀ n : ℕ, T.dist (h ^ n • v) (h ^ (n + 1) • v) = T.dist v (h • v) := fun n => by
    rw [pow_succ, mul_smul, hdist]
  have h2 : ∀ n : ℕ, T.dist (h ^ n • v) (h ^ (n + 2) • v) = 2 * T.dist v (h • v) := fun n => by
    have e : T.dist (h⁻¹ • v) v + T.dist v (h • v) = T.dist (h⁻¹ • v) (h • v) := hv
    rw [← hdist h, smul_inv_smul, ← hdist h (h⁻¹ • v), smul_inv_smul, smul_smul, ← pow_two] at e
    rw [pow_add, mul_smul, hdist, ← e, two_mul]
  suffices key : ∀ n : ℕ, T.dist v (h ^ n • v) = n * T.dist v (h • v) ∧
      T.dist v (h ^ (n + 1) • v) = (n + 1) * T.dist v (h • v) from (key n).1
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨by exact_mod_cast ih.2, ?_⟩
    rw [dist_eq_add_of_overlap hT (b := h ^ n • v) (c := h ^ (n + 1) • v) ?_ ?_ ?_, ih.1, h2]
    · ring
    · exact fun e => h0 (by rw [← hstep n, e, dist_self])
    · rw [ih.1, ih.2, hstep]
      ring
    · rw [h2, hstep, hstep, two_mul]

/-- If a power fixes some vertex, then a vertex between its translates is fixed. -/
theorem smul_eq_of_zpow_smul_eq {v w : V} (hv : Between T (h⁻¹ • v) (h • v) v) {m : ℤ} (hm : m ≠ 0)
    (hw : h ^ m • w = w) : h • v = v := by
  by_contra hne
  have h0 : 0 < T.dist v (h • v) := hT.connected.pos_dist_of_ne fun e => hne e.symm
  set k := m.natAbs * (2 * T.dist v w + 1)
  have hk : h ^ k • w = w := by
    have : h ^ (m.natAbs : ℤ) ∈ stabilizer G w := by
      rcases Int.natAbs_eq m with e | e
      · rwa [← e]
      · rw [← neg_neg (m.natAbs : ℤ), ← e, zpow_neg]
        exact inv_mem hw
    rw [zpow_natCast] at this
    rw [pow_mul]
    exact pow_mem this _
  have h1 := hT.connected.dist_triangle (u := v) (v := w) (w := h ^ k • v)
  have h2 : T.dist w (h ^ k • v) = T.dist v w := by
    conv_lhs => rw [← hk]
    rw [Canon.TreePotential.dist_smul hT hadj, dist_comm]
  rw [dist_pow_smul_of_between hT hadj hv, h2] at h1
  have h3 : 2 * T.dist v w + 1 ≤ k := Nat.le_mul_of_pos_left _ (Int.natAbs_pos.2 hm)
  have h4 : k ≤ k * T.dist v (h • v) := Nat.le_mul_of_pos_right _ h0
  omega

/-- **The vertices of the axis** of a translation are those between their translates. -/
theorem IsLine.between_iff {γ : ℤ → V} (hγ : IsLine T γ) {l : ℤ} (hl0 : l ≠ 0)
    (hl : ∀ i, h • γ i = γ (i + l)) {v : V} :
    Between T (h⁻¹ • v) (h • v) v ↔ v ∈ Set.range γ := by
  have hdist : ∀ (g : G) x y, T.dist (g • x) (g • y) = T.dist x y := fun g x y =>
    Canon.TreePotential.dist_smul hT hadj g x y
  constructor
  · intro hv
    have hpow := dist_pow_smul_of_between hT hadj hv
    have hline : ∀ n : ℕ, h ^ n • γ 0 = γ (n * l) := fun n => by
      rw [← zpow_natCast, IsLine.zpow_smul hl, zero_add]
    have hl1 : ∀ n : ℕ, n ≤ (0 - n * l : ℤ).natAbs := fun n => by
      rw [zero_sub, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_right n (Int.natAbs_pos.2 hl0)
    set D := T.dist v (γ 0) with hD
    have hv0 : 0 < T.dist v (h • v) := Nat.pos_of_ne_zero fun h0 => by
      have h1 := hT.connected.dist_triangle (u := γ 0) (v := v) (w := h ^ (2 * D + 1) • γ 0)
      have h2 := hT.connected.dist_triangle (u := v) (v := h ^ (2 * D + 1) • v)
        (w := h ^ (2 * D + 1) • γ 0)
      rw [hdist, hpow, h0, mul_zero, zero_add] at h2
      rw [dist_comm (u := γ 0) (v := v), hline, hγ, ← hline] at h1
      have := hl1 (2 * D + 1)
      omega
    -- the vertex is in the middle of a long segment
    set g := h ^ (D + 1) with hg
    have h1 : T.dist (g⁻¹ • v) v = (D + 1) * T.dist v (h • v) := by
      rw [← hdist g, smul_inv_smul, hpow]
    have h2 : T.dist v (g • v) = (D + 1) * T.dist v (h • v) := hpow _
    have hmid : Between T (g⁻¹ • v) (g • v) v := by
      show _ + _ = _
      rw [h1, h2, ← hdist g (g⁻¹ • v), smul_inv_smul, smul_smul, hg, ← pow_add, hpow]
      ring
    have h3 : D < (D + 1) * T.dist v (h • v) := Nat.lt_of_lt_of_le D.lt_succ_self
      (Nat.le_mul_of_pos_right _ hv0)
    have h4 := between_of_close hT hmid (p' := g⁻¹ • γ 0) (q' := g • γ 0)
      (by rwa [hdist, h1]) (by rwa [hdist, dist_comm (u := g • v), h2])
    rw [hg, ← zpow_natCast, ← zpow_neg, IsLine.zpow_smul hl, IsLine.zpow_smul hl] at h4
    exact hγ.mem_range_of_between hT h4
  · rintro ⟨i, rfl⟩
    have := hl (i - l)
    rw [sub_add_cancel] at this
    show _ + _ = _
    rw [inv_smul_eq_iff.2 this.symm, hl, hγ, hγ, hγ]
    omega

end Axis

namespace PowerClass

variable {c : PowerClass G} {v w x : V}

/-- **A class lives at a vertex** that lies between its translates by a member of the class and by
the inverse. -/
def LivesAt (T : SimpleGraph V) (c : PowerClass G) (v : V) : Prop :=
  ∃ h : G, mk h = c ∧ Between T (h⁻¹ • v) (h • v) v

/-- A class lives at the vertices that are fixed by a member. -/
theorem Meets.livesAt (h : c.Meets (stabilizer G v)) : c.LivesAt T v := by
  obtain ⟨h, hv, e⟩ := h
  refine ⟨h, e, ?_⟩
  rw [mem_stabilizer_iff.1 hv, mem_stabilizer_iff.1 (inv_mem hv)]
  simp [Between]

section Tree

variable (hT : T.IsTree) (hadj : PreservesAdj G T)
include hT hadj

/-- The action carries the vertices at which a class lives to those of the image. -/
theorem LivesAt.smul (h : c.LivesAt T v) (g : G) : (g • c).LivesAt T (g • v) := by
  obtain ⟨h, rfl, e⟩ := h
  refine ⟨g * h * g⁻¹, (smul_mk g h).symm, ?_⟩
  simpa [mul_smul] using e.smul hT hadj g

/-- If a member of a class fixes a vertex, the class lives only at vertices fixed by members. -/
theorem LivesAt.meets (hv : c.LivesAt T v) (hw : c.Meets (stabilizer G w)) :
    c.Meets (stabilizer G v) := by
  obtain ⟨h, rfl, e⟩ := hv
  obtain ⟨m, hm, hw⟩ := meets_mk.1 hw
  exact ⟨h, smul_eq_of_zpow_smul_eq hT hadj e hm hw, rfl⟩

/-- **The line of a class** whose members fix no vertex: the members are translations of one line,
and the class lives at the vertices of this line. -/
theorem exists_isLine (hc : ∀ v : V, ¬ c.Meets (stabilizer G v)) :
    ∃ γ, IsLine T γ ∧ (∀ v, c.LivesAt T v ↔ v ∈ Set.range γ) ∧
      ∀ h, mk h = c → ∃ l : ℤ, l ≠ 0 ∧ ∀ i, h • γ i = γ (i + l) := by
  have hper : ∀ h, mk h = c → ∀ x : V, ∀ m : ℤ, m ≠ 0 → h ^ m • x ≠ x := fun h hh x m hm e =>
    hc x (hh ▸ meets_mk.2 ⟨m, hm, e⟩)
  obtain ⟨h, rfl⟩ := mk_surjective c
  obtain ⟨γ, hγ, l, hl0, hl⟩ := UniversalPairing.exists_isLine hT hadj (hper h rfl)
  -- the members of the class have the same axis
  have key : ∀ k, mk k = mk h → ∃ δ, IsLine T δ ∧ Set.range δ = Set.range γ ∧
      ∃ l' : ℤ, l' ≠ 0 ∧ ∀ i, k • δ i = δ (i + l') := fun k hk => by
    obtain ⟨δ, hδ, l', hl0', hl'⟩ := UniversalPairing.exists_isLine hT hadj (hper k hk)
    obtain ⟨m, n, hm, hn, e⟩ := mk_eq_mk.1 hk
    refine ⟨δ, hδ, Set.ext fun v => ?_, l', hl0', hl'⟩
    rw [← hδ.between_iff hT hadj (mul_ne_zero hm hl0') (IsLine.zpow_smul hl' m), e,
      hγ.between_iff hT hadj (mul_ne_zero hn hl0) (IsLine.zpow_smul hl n)]
  refine ⟨γ, hγ, fun v => ⟨fun ⟨k, hk, e⟩ => ?_, fun hv =>
    ⟨h, rfl, (hγ.between_iff hT hadj hl0 hl).2 hv⟩⟩, fun k hk => ?_⟩
  · obtain ⟨δ, hδ, e', l', hl0', hl'⟩ := key k hk
    rw [← e']
    exact (hδ.between_iff hT hadj hl0' hl').1 e
  · obtain ⟨δ, hδ, e', l', hl0', hl'⟩ := key k hk
    obtain ⟨ε, s, hε, hs⟩ := hγ.exists_smul_eq hT hadj (g := k) fun i => by
      obtain ⟨j, hj⟩ := e'.symm ▸ Set.mem_range_self (f := γ) i
      rw [← hj, hl', ← e']
      exact Set.mem_range_self _
    have h1 := hper k hk
    rcases hε with rfl | rfl
    · refine ⟨s, fun h0 => h1 (γ 0) 1 one_ne_zero ?_, fun i => by rw [hs, one_mul]⟩
      rw [zpow_one, hs, h0, mul_zero, add_zero]
    · refine absurd ?_ (h1 (γ 0) 2 two_ne_zero)
      rw [zpow_two, mul_smul, hs, hs]
      congr 1
      ring

/-- Every class lives at a vertex. -/
theorem exists_livesAt (c : PowerClass G) : ∃ v, c.LivesAt T v := by
  by_cases hc : ∃ v : V, c.Meets (stabilizer G v)
  · exact ⟨_, hc.choose_spec.livesAt⟩
  · obtain ⟨γ, -, h, -⟩ := exists_isLine hT hadj (not_exists.1 hc)
    exact ⟨γ 0, (h _).2 ⟨0, rfl⟩⟩

/-- **The vertices at which a class lives form a subtree.** -/
theorem LivesAt.of_between (hv : c.LivesAt T v) (hw : c.LivesAt T w) (hx : Between T v w x) :
    c.LivesAt T x := by
  by_cases hc : ∃ v : V, c.Meets (stabilizer G v)
  · obtain ⟨u, hu⟩ := hc
    exact ((hv.meets hT hadj hu).of_between hT hadj (hw.meets hT hadj hu) hx).livesAt
  · obtain ⟨γ, hγ, h, -⟩ := exists_isLine hT hadj (not_exists.1 hc)
    obtain ⟨i, rfl⟩ := (h v).1 hv
    obtain ⟨j, rfl⟩ := (h w).1 hw
    exact (h x).2 (hγ.mem_range_of_between hT hx)

end Tree

end PowerClass

/-- **Gluing along subtrees.**  Let every point of a set have a subtree that is not empty.
Functions at the vertices which agree at the ends of every edge of the subtree come from one
function. -/
theorem existsUnique_glue (hT : T.IsTree) {W E : Type*} {S : W → Set V} (hne : ∀ w, (S w).Nonempty)
    (hS : ∀ w, ∀ x ∈ S w, ∀ y ∈ S w, ∀ z, Between T x y z → z ∈ S w) (F : V → W → E)
    (hF : ∀ x y, T.Adj x y → ∀ w, x ∈ S w → y ∈ S w → F x w = F y w) :
    ∃! f : W → E, ∀ x w, x ∈ S w → f w = F x w := by
  have key : ∀ (w : W) (n : ℕ) (x y : V), T.dist x y = n → x ∈ S w → y ∈ S w → F x w = F y w := by
    intro w n
    induction n with
    | zero => exact fun x y h _ _ => by rw [hT.connected.dist_eq_zero_iff.1 h]
    | succ n ih =>
      intro x y h hx hy
      obtain ⟨z, hz, hzd⟩ := exists_between hT x y (i := 1) (by omega)
      have hz' := hS w x hx y hy z hz
      have e : T.dist x z + T.dist z y = T.dist x y := hz
      exact (hF x z (dist_eq_one_iff_adj.1 hzd) w hx hz').trans (ih z y (by omega) hz' hy)
  choose v hv using hne
  exact ⟨fun w => F (v w) w, fun x w hx => key w _ _ _ rfl (hv w) hx,
    fun f hf => funext fun w => hf _ w (hv w)⟩

end UniversalPairing
