import Canon.Lemmas.Jacobi.EpsilonWeight

/-!
# Trivalent graphs with two and with four vertices

A graph with a loop has class zero over every ring if the loop is joined to another vertex. So the
graphs with two vertices are integral multiples of the theta graph, and the connected graphs with
four vertices are integral multiples of the tetrahedron. The necklace, the graph with two double
edges, is twice the tetrahedron.

* `FurtherNotions.SmallGraphs.cls_necklace`: the necklace is twice the tetrahedron.
* `FurtherNotions.SmallGraphs.exists_cls_eq_zsmul_cls_theta`: graphs with two vertices.
* `FurtherNotions.SmallGraphs.exists_cls_eq_zsmul_cls_tetrahedron`: graphs with four vertices.
-/

open Jacobi Jacobi.Diagram Equiv

namespace FurtherNotions.SmallGraphs

section Loop

variable {V L : Type*} [DecidableEq V] [DecidableEq L] [Fintype V] {R : Type*} [CommRing R]

/-- **A loop that is joined to another vertex kills the class**, over every ring. -/
theorem cls_eq_zero_of_loop (D : Diagram V L) {n w : V} (hnw : w ≠ n) {i j k l : Fin 3}
    (h : D.pair (Sum.inl (n, i)) = Sum.inl (n, j)) (h' : D.pair (Sum.inl (w, l)) = Sum.inl (n, k)) :
    D.cls R = 0 := by
  have hk : ∀ i', D.pair (Sum.inl (n, i')) = Sum.inl (n, k) → False := fun i' hi => by
    have := D.pair.injective (hi.trans h'.symm)
    simp [hnw.symm] at this
  have hij : i ≠ j := fun e => D.pair_ne _ (e ▸ h)
  have hjk : j ≠ k := fun e => hk i (e ▸ h)
  have h0 : D.pair (Sum.inl (n, j)) = Sum.inl (n, i) := by rw [← h, D.pair_pair]
  have hik : i ≠ k := fun e => hk j (e ▸ h0)
  have h1 : D.pair (Sum.inl (n, k + 1)) = Sum.inl (n, k + 2) := by
    have h2 : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
        (i = k + 1 ∧ j = k + 2) ∨ (j = k + 1 ∧ i = k + 2) := by decide
    rcases h2 i j k hij hjk hik with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h, h0]
  have h2 : D.conj (swap (Sum.inl (n, k + 1)) (Sum.inl (n, k + 2))) = D := by
    rw [← h1, conj_swap_self_pair]
  have h3 : (D.conj (swap (Sum.inl (w, l + 2)) (Sum.inl (n, k + 2)))).conj
      (swap (Sum.inl (n, k + 1)) (Sum.inl (n, k + 2))) =
        D.conj (swap (Sum.inl (w, l + 2)) (Sum.inl (n, k + 1))) := by
    rw [← conj_mul, mul_swap_eq_swap_mul, swap_apply_of_ne_of_ne (by simp [hnw]) (by simp [hnw]),
      swap_apply_right, conj_mul, h2]
  have h4 : ∀ k : Fin 3, k + 1 ≠ k + 2 := by decide
  rw [cls_ihx_slots D hnw h', ← h3, cls_swap_slots _ _ (h4 k), neg_add_cancel]

/-- **A graph without legs that has a loop has class zero**, over every ring. -/
theorem cls_eq_zero_of_loop_of_isEmpty (D : Diagram V Empty) {n : V} {i j : Fin 3}
    (h : D.pair (Sum.inl (n, i)) = Sum.inl (n, j)) : D.cls R = 0 := by
  have hij : i ≠ j := fun e => D.pair_ne _ (e ▸ h)
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    clear * - i j
    revert i j
    decide
  have h0 : D.pair (Sum.inl (n, j)) = Sum.inl (n, i) := by rw [← h, D.pair_pair]
  rcases hx : D.pair (Sum.inl (n, k)) with ⟨w, l⟩ | e
  · refine cls_eq_zero_of_loop D (w := w) (l := l) (k := k) (fun e => ?_) h (by
      rw [← hx, D.pair_pair])
    subst e
    have h1 : ∀ i j k l : Fin 3, i ≠ j → k ≠ i → k ≠ j → l = i ∨ l = j ∨ l = k := by decide
    rcases h1 i j k l hij hk.1 hk.2 with rfl | rfl | rfl
    · exact hk.2 (Prod.ext_iff.1 (Sum.inl_injective (D.pair.injective (hx.trans h0.symm)))).2
    · exact hk.1 (Prod.ext_iff.1 (Sum.inl_injective (D.pair.injective (hx.trans h.symm)))).2
    · exact D.pair_ne _ hx
  · exact e.elim

end Loop

/-- The class of a graph with two vertices and no legs is an integral multiple of the class of the
theta graph, over every ring. -/
theorem exists_cls_eq_zsmul_cls_theta (R : Type*) [CommRing R] (D : Diagram (Fin 2) Empty) :
    ∃ c : ℤ, D.cls R = c • theta.cls R := by
  by_cases h : ∃ i j, D.pair (Sum.inl (0, i)) = Sum.inl (0, j)
  · obtain ⟨i, j, hij⟩ := h
    exact ⟨0, by rw [cls_eq_zero_of_loop_of_isEmpty D hij, zero_smul]⟩
  · push Not at h
    obtain ⟨τ, rfl⟩ := exists_eq_theta_conj_slotPerm D h
    exact ⟨_, cls_conj_slotPerm theta 1 τ⟩

/-- The pairing of the tetrahedron. -/
def tetrahedronFun : HalfEdge (Fin 4) Empty → HalfEdge (Fin 4) Empty
  | Sum.inl (v, i) => Sum.inl (v.succAbove i, i.predAbove v)
  | Sum.inr e => Sum.inr e

/-- The tetrahedron: every vertex is joined to each of the three others, and its half-edges are in
the order of these vertices. -/
def tetrahedron : Diagram (Fin 4) Empty where
  pair := Function.Involutive.toPerm tetrahedronFun (by unfold Function.Involutive; decide)
  pair_pair := by decide
  pair_ne := by decide

/-- **The necklace, the graph with two double edges, is twice the tetrahedron.** -/
theorem cls_necklace (R : Type*) [CommRing R] : necklace.cls R = 2 • tetrahedron.cls R := by
  have h1 : necklace.conj (swap (Sum.inl (1, 2)) (Sum.inl (2, 1))) =
      (((tetrahedron.conj (slotPerm Empty 0 (swap 0 2))).conj (slotPerm Empty 1 (swap 0 1))).conj
        (slotPerm Empty 2 (swap 0 1))).conj (slotPerm Empty 3 (swap 1 2)) := by
    ext x
    revert x
    decide
  have h2 : necklace.conj (swap (Sum.inl (1, 2)) (Sum.inl (2, 2))) =
      ((tetrahedron.conj (slotPerm Empty 0 (swap 0 2))).conj (slotPerm Empty 1 (swap 0 1))).conj
        (slotPerm Empty 2 (swap 0 2 * swap 1 2)) := by
    ext x
    revert x
    decide
  rw [cls_ihx necklace (v := 1) (w := 2) (by decide) (by decide), h1, h2]
  simp only [cls_conj_slotPerm, Perm.sign_mul]
  simp [two_smul]

/-- The class of the tetrahedron does not vanish in characteristic zero. -/
theorem cls_tetrahedron_ne_zero (R : Type*) [CommRing R] [CharZero R] :
    tetrahedron.cls R ≠ 0 := fun h =>
  cls_necklace_ne_zero R (by rw [cls_necklace, h, smul_zero])

/-- A graph in which any two of the four vertices are joined is the tetrahedron up to sign. -/
theorem exists_cls_eq_of_adj (R : Type*) [CommRing R] (D : Diagram (Fin 4) Empty)
    (h : ∀ v w, v ≠ w → ∃ i j, D.pair (Sum.inl (v, i)) = Sum.inl (w, j)) :
    ∃ c : ℤ, D.cls R = c • tetrahedron.cls R := by
  choose s t hst using fun (v : Fin 4) (k : Fin 3) => h v (v.succAbove k) (v.succAbove_ne k).symm
  have hs : ∀ v, Function.Injective (s v) := fun v k k' hk => by
    have h1 := (hst v k).symm.trans
      ((congrArg (fun i => D.pair (Sum.inl (v, i))) hk).trans (hst v k'))
    exact Fin.succAbove_right_injective (Prod.ext_iff.1 (Sum.inl_injective h1)).1
  let σ : Fin 4 → Perm (Fin 3) := fun v =>
    Equiv.ofBijective (s v) (Finite.injective_iff_bijective.1 (hs v))
  have hσ : ∀ v k, D.pair (Sum.inl (v, σ v k)) =
      Sum.inl (v.succAbove k, σ (v.succAbove k) (k.predAbove v)) := fun v k => by
    have h1 : D.pair (Sum.inl (v, s v k)) = _ := hst v k
    obtain ⟨m, hm⟩ := (σ (v.succAbove k)).surjective (t v k)
    have h2 : D.pair (Sum.inl (v.succAbove k, t v k)) = Sum.inl (v, s v k) := by
      rw [← h1, D.pair_pair]
    rw [← hm] at h2
    have h3 := (hst (v.succAbove k) m).symm.trans h2
    have h4 : (v.succAbove k).succAbove m = v := (Prod.ext_iff.1 (Sum.inl_injective h3)).1
    have h5 : m = k.predAbove v := by
      apply Fin.succAbove_right_injective (p := v.succAbove k)
      rw [h4, Fin.succAbove_succAbove_predAbove]
    exact h1.trans (by rw [← h5, hm])
  have key : D = (((tetrahedron.conj (slotPerm Empty 0 (σ 0))).conj (slotPerm Empty 1 (σ 1))).conj
      (slotPerm Empty 2 (σ 2))).conj (slotPerm Empty 3 (σ 3)) := by
    rw [← conj_mul, ← conj_mul, ← conj_mul]
    set g : Perm (HalfEdge (Fin 4) Empty) := slotPerm Empty 3 (σ 3) * slotPerm Empty 2 (σ 2) *
      slotPerm Empty 1 (σ 1) * slotPerm Empty 0 (σ 0) with hg
    have h1 : ∀ v i, g (Sum.inl (v, i)) = Sum.inl (v, σ v i) := fun v i => by
      rw [hg, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply]
      fin_cases v
      · simp [slotPerm_inl_of_ne]
      · simp [slotPerm_inl_of_ne]
      · simp [slotPerm_inl_of_ne]
      · simp [slotPerm_inl_of_ne]
    ext x
    obtain ⟨y, rfl⟩ := g.surjective x
    rw [map_pair_apply]
    rcases y with ⟨v, i⟩ | e
    · rw [h1, hσ]
      exact (h1 _ _).symm
    · exact e.elim
  rw [key]
  simp only [cls_conj_slotPerm, smul_smul]
  exact ⟨_, rfl⟩

/-- A graph with an edge between `v` and `y`, two edges from `v` to `x`, two from `y` to `b` and one
between `x` and `b` is a multiple of the tetrahedron, by the relation IHX at the first edge. -/
theorem exists_cls_eq_of_double (R : Type*) [CommRing R] (D : Diagram (Fin 4) Empty)
    {v y x b : Fin 4} (hd : [v, y, x, b].Nodup) {i j : Fin 3}
    (h : D.pair (Sum.inl (v, i)) = Sum.inl (y, j))
    (hx : ∀ i' ≠ i, ∃ k, D.pair (Sum.inl (v, i')) = Sum.inl (x, k))
    (hb : ∀ j' ≠ j, ∃ k, D.pair (Sum.inl (y, j')) = Sum.inl (b, k)) 
    (hxb : ∃ k l, D.pair (Sum.inl (x, k)) = Sum.inl (b, l)) :
    ∃ c : ℤ, D.cls R = c • tetrahedron.cls R := by
  have hn : ∀ v y x b : Fin 4, [v, y, x, b].Nodup →
      v ≠ y ∧ v ≠ x ∧ v ≠ b ∧ y ≠ x ∧ y ≠ b ∧ x ≠ b ∧ ∀ z, z = v ∨ z = y ∨ z = x ∨ z = b := by
    decide
  obtain ⟨hvy, hvx, hvb, hyx, hyb, hxb', hall⟩ := hn v y x b hd
  have key : ∀ j' ≠ j, ∃ c : ℤ, (D.conj (swap (Sum.inl (v, i + 2)) (Sum.inl (y, j')))).cls R =
      c • tetrahedron.cls R := by
    intro j' hj'
    have hi : ∀ i : Fin 3, i ≠ i + 2 ∧ i + 1 ≠ i ∧ i + 1 ≠ i + 2 ∧ i + 2 ≠ i := by decide
    obtain ⟨hi1, hi2, hi3, hi4⟩ := hi i
    obtain ⟨j'', hj1, hj2⟩ : ∃ j'' : Fin 3, j'' ≠ j ∧ j'' ≠ j' := by
      clear * - j j'
      revert j j'
      decide
    have hp : ∀ z, (D.conj (swap (Sum.inl (v, i + 2)) (Sum.inl (y, j')))).pair z =
        swap (Sum.inl (v, i + 2)) (Sum.inl (y, j'))
          (D.pair (swap (Sum.inl (v, i + 2)) (Sum.inl (y, j')) z)) := fun z => by
      rw [map_pair, symm_swap]
    have hf : ∀ z k, z ≠ v → z ≠ y → swap (Sum.inl (v, i + 2)) (Sum.inl (y, j'))
        (Sum.inl (z, k) : HalfEdge (Fin 4) Empty) = Sum.inl (z, k) := fun z k h1 h2 =>
      swap_apply_of_ne_of_ne (by simp [h1]) (by simp [h2])
    obtain ⟨k₁, h₁⟩ := hx (i + 1) hi2
    obtain ⟨k₂, h₂⟩ := hx (i + 2) hi4
    obtain ⟨k₃, h₃⟩ := hb j' hj'
    obtain ⟨k₄, h₄⟩ := hb j'' hj1
    obtain ⟨k₅, l₅, h₅⟩ := hxb
    have hv : ∀ k, k ≠ i + 2 → swap (Sum.inl (v, i + 2)) (Sum.inl (y, j'))
        (Sum.inl (v, k) : HalfEdge (Fin 4) Empty) = Sum.inl (v, k) := fun k hk =>
      swap_apply_of_ne_of_ne (by simp [hk]) (by simp [hvy])
    have hy : ∀ k, k ≠ j' → swap (Sum.inl (v, i + 2)) (Sum.inl (y, j'))
        (Sum.inl (y, k) : HalfEdge (Fin 4) Empty) = Sum.inl (y, k) := fun k hk =>
      swap_apply_of_ne_of_ne (by simp [hvy.symm]) (by simp [hk])
    refine exists_cls_eq_of_adj R _ ?_
    generalize hE : D.conj (swap (Sum.inl (v, i + 2)) (Sum.inl (y, j'))) = E
    rw [hE] at hp
    have e₁ : E.pair (Sum.inl (v, i)) = Sum.inl (y, j) := by rw [hp, hv _ hi1, h, hy _ hj'.symm]
    have e₂ : E.pair (Sum.inl (v, i + 1)) = Sum.inl (x, k₁) := by
      rw [hp, hv _ hi3, h₁, hf _ _ hvx.symm hyx.symm]
    have e₃ : E.pair (Sum.inl (v, i + 2)) = Sum.inl (b, k₃) := by
      rw [hp, swap_apply_left, h₃, hf _ _ hvb.symm hyb.symm]
    have e₄ : E.pair (Sum.inl (y, j')) = Sum.inl (x, k₂) := by
      rw [hp, swap_apply_right, h₂, hf _ _ hvx.symm hyx.symm]
    have e₅ : E.pair (Sum.inl (y, j'')) = Sum.inl (b, k₄) := by
      rw [hp, hy _ hj2, h₄, hf _ _ hvb.symm hyb.symm]
    have e₆ : E.pair (Sum.inl (x, k₅)) = Sum.inl (b, l₅) := by
      rw [hp, hf _ _ hvx.symm hyx.symm, h₅, hf _ _ hvb.symm hyb.symm]
    have hs : ∀ {p q : Fin 4} {k l : Fin 3}, E.pair (Sum.inl (p, k)) = Sum.inl (q, l) →
        ∃ i j, E.pair (Sum.inl (q, i)) = Sum.inl (p, j) := fun {p q k l} h =>
      ⟨l, k, by rw [← h, E.pair_pair]⟩
    intro p q hpq
    rcases hall p with rfl | rfl | rfl | rfl <;> rcases hall q with rfl | rfl | rfl | rfl
    exacts [absurd rfl hpq, ⟨_, _, e₁⟩, ⟨_, _, e₂⟩, ⟨_, _, e₃⟩, hs e₁, absurd rfl hpq, ⟨_, _, e₄⟩,
      ⟨_, _, e₅⟩, hs e₂, hs e₄, absurd rfl hpq, ⟨_, _, e₆⟩, hs e₃, hs e₅, hs e₆, absurd rfl hpq]
  obtain ⟨c₁, h₁⟩ := key (j + 1) (by clear * -; revert j; decide)
  obtain ⟨c₂, h₂⟩ := key (j + 2) (by clear * -; revert j; decide)
  exact ⟨c₁ + c₂, by rw [cls_ihx_slots D hvy h, h₁, h₂, add_smul]⟩

/-- **The class of a connected graph with four vertices and no legs is an integral multiple of the
class of the tetrahedron**, over every ring. -/
theorem exists_cls_eq_zsmul_cls_tetrahedron (R : Type*) [CommRing R] (D : Diagram (Fin 4) Empty)
    (hD : D.Connected) : ∃ c : ℤ, D.cls R = c • tetrahedron.cls R := by
  by_cases hl : ∃ v i j, D.pair (Sum.inl (v, i)) = Sum.inl (v, j)
  · obtain ⟨v, i, j, h⟩ := hl
    exact ⟨0, by rw [cls_eq_zero_of_loop_of_isEmpty D h, zero_smul]⟩
  push Not at hl
  by_cases hadj : ∀ v w, v ≠ w → ∃ i j, D.pair (Sum.inl (v, i)) = Sum.inl (w, j)
  · exact exists_cls_eq_of_adj R D hadj
  push Not at hadj
  obtain ⟨v, b, hvb, hnb⟩ := hadj
  have hN : ∀ x : Fin 4 × Fin 3, ∃ y, D.pair (Sum.inl x) = Sum.inl y := fun x => by
    rcases h : D.pair (Sum.inl x) with y | e
    exacts [⟨y, rfl⟩, e.elim]
  choose N hN using hN
  have hNN : ∀ x, N (N x) = x := fun x => Sum.inl_injective (by rw [← hN, ← hN, D.pair_pair])
  let m : Fin 4 → Fin 4 → ℕ := fun p q => (Finset.univ.filter fun i => (N (p, i)).1 = q).card
  have hpq : ∀ {p q i}, (N (p, i)).1 = q → N (p, i) = (q, (N (p, i)).2) := fun h => Prod.ext h rfl
  have hm : ∀ p q, m p q = m q p := fun p q => by
    have h1 : ∀ p q i, (N (p, i)).1 = q → N (q, (N (p, i)).2) = (p, i) := fun p q i h => by
      rw [← hpq h, hNN]
    refine Finset.card_nbij' (fun i => (N (p, i)).2) (fun j => (N (q, j)).2) ?_ ?_ ?_ ?_
    · exact fun i hi => Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, congrArg Prod.fst
        (h1 p q i (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2)⟩)
    · exact fun i hi => Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, congrArg Prod.fst
        (h1 q p i (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2)⟩)
    · exact fun i hi => congrArg Prod.snd (h1 p q i (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2)
    · exact fun i hi => congrArg Prod.snd (h1 q p i (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2)
  have hsum : ∀ p, ∑ q, m p q = 3 := fun p =>
    (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
      (f := fun i => (N (p, i)).1) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)).symm
  have hconn : ∀ p q, m p q ≠ 3 := fun p q h => by
    have h1 : ∀ p q, m p q = 3 → ∀ i, (N (p, i)).1 = q := fun p q h i =>
      Finset.card_filter_eq_iff.1 (h.trans (Finset.card_fin 3).symm) i (Finset.mem_univ i)
    obtain ⟨r, hrp, hrq⟩ : ∃ r, r ≠ p ∧ r ≠ q := by
      clear * - p q
      revert p q
      decide
    have h2 : ∀ z, D.Linked (Sum.inl p) z → z = Sum.inl p ∨ z = Sum.inl q := fun z hz => by
      induction hz with
      | refl => exact Or.inl rfl
      | tail _ hz ih =>
        obtain ⟨⟨w, i⟩ | e, hx, rfl⟩ := hz
        · rw [hN]
          rcases ih with rfl | rfl
          · obtain rfl := Sum.inl_injective hx
            exact Or.inr (congrArg Sum.inl (h1 _ _ h i))
          · obtain rfl := Sum.inl_injective hx
            exact Or.inl (congrArg Sum.inl (h1 _ _ ((hm _ _).trans h) i))
        · exact e.elim
    rcases h2 _ (hD.2 _ (Sum.inl r)) with h | h
    exacts [hrp (Sum.inl_injective h), hrq (Sum.inl_injective h)]
  have hself : ∀ p, m p p = 0 := fun p => Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2
    fun i _ h => hl p i _ ((hN _).trans (congrArg Sum.inl (hpq h))))
  have hvb' : m v b = 0 := Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2
    fun i _ h => hnb i _ ((hN _).trans (congrArg Sum.inl (hpq h))))
  have fin : ∀ x y, [v, y, x, b].Nodup → m v y = 1 → m y x = 0 → m x b ≠ 0 →
      ∃ c : ℤ, D.cls R = c • tetrahedron.cls R := by
    intro x y hd h1 h2 h3
    have hall : ∀ v y x b : Fin 4, [v, y, x, b].Nodup → ∀ z, z = v ∨ z = y ∨ z = x ∨ z = b := by
      decide
    have hne : ∀ {p q i}, m p q = 0 → (N (p, i)).1 ≠ q := fun h =>
      Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 h) (Finset.mem_univ _)
    have hone : ∀ {p q i i'}, m p q = 1 → (N (p, i)).1 = q → i' ≠ i → (N (p, i')).1 ≠ q :=
      fun h hi hne hi' => hne (Finset.card_le_one.1 h.le _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi'⟩) _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩))
    have hpos : ∀ {p q}, m p q ≠ 0 → ∃ i, (N (p, i)).1 = q := fun h =>
      let ⟨i, hi⟩ := Finset.card_ne_zero.1 h
      ⟨i, (Finset.mem_filter.1 hi).2⟩
    obtain ⟨i, hi⟩ := hpos (h1.trans_ne one_ne_zero)
    obtain ⟨k, hk⟩ := hpos h3
    have hi' : (N (y, (N (v, i)).2)).1 = v := by rw [← hpq hi, hNN]
    refine exists_cls_eq_of_double R D hd ((hN _).trans (congrArg Sum.inl (hpq hi)))
      (fun i' hne' => ?_) (fun j' hne' => ?_) ⟨k, _, (hN _).trans (congrArg Sum.inl (hpq hk))⟩
    · refine ⟨_, (hN _).trans (congrArg Sum.inl (hpq ?_))⟩
      rcases hall v y x b hd (N (v, i')).1 with h | h | h | h
      exacts [absurd h (hne (hself v)), absurd h (hone h1 hi hne'), h, absurd h (hne hvb')]
    · refine ⟨_, (hN _).trans (congrArg Sum.inl (hpq ?_))⟩
      rcases hall v y x b hd (N (y, j')).1 with h | h | h | h
      exacts [absurd h (hone ((hm y v).trans h1) hi' hne'), absurd h (hne (hself y)),
        absurd h (hne h2), h]
  obtain ⟨x, y, hd, hd', hu⟩ : ∃ x y, [v, y, x, b].Nodup ∧ [v, x, y, b].Nodup ∧
      ∀ f : Fin 4 → ℕ, ∑ q, f q = f v + f b + f x + f y := by
    obtain ⟨x, y, h1, h2, h3⟩ : ∃ x y, [v, y, x, b].Nodup ∧ [v, x, y, b].Nodup ∧
        (Finset.univ : Finset (Fin 4)) = {v, b, x, y} := by
      clear * - hvb
      revert v b
      decide
    refine ⟨x, y, h1, h2, fun f => ?_⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
    rw [h3, Finset.sum_insert, Finset.sum_insert, Finset.sum_pair]
    · ring
    · exact fun e => h1.2.1.1 e.symm
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun e => h1.2.2.1 e.symm, fun e => h1.2.1.2 e.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hvb, h1.1.2.1, h1.1.1⟩
  have s1 := (hu _).symm.trans (hsum v)
  have s2 := (hu _).symm.trans (hsum b)
  have s3 := (hu _).symm.trans (hsum x)
  have s4 := (hu _).symm.trans (hsum y)
  rw [hself, hvb'] at s1
  rw [hself, hm b v, hvb'] at s2
  rw [hself, hm x v, hm x b] at s3
  rw [hself, hm y v, hm y b, hm y x] at s4
  have t1 := hconn v x
  have t2 := hconn v y
  have t3 := hconn b x
  have t4 := hconn b y
  rcases (by omega : (m v y = 1 ∧ m x y = 0 ∧ m b x ≠ 0) ∨ (m v x = 1 ∧ m x y = 0 ∧ m b y ≠ 0))
    with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact fin x y hd h1 ((hm y x).trans h2) (by rwa [hm x b])
  · exact fin y x hd' h1 h2 (by rwa [hm y b])

end FurtherNotions.SmallGraphs
