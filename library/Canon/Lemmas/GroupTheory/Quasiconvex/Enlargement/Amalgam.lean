/-
Enlarging a quasiconvex subgroup by a deep piece of a stabiliser.
-/
import Canon.Lemmas.GroupTheory.DehnFilling.Filling
import Canon.Lemmas.GroupTheory.Quasiconvex.Enlargement.Angle
import Canon.Lemmas.GroupTheory.Quasiconvex.Separable

/-!
# Enlarging a quasiconvex subgroup by a deep piece of a stabiliser

Let `L` be quasiconvex and `A` a subgroup of finite index of a stabiliser `P` that contains
`L ⊓ P` and has no short elements outside `L`.  Then every element of `L ⊔ A` is the end of a
broken line whose corners are in `L ⊔ A`, so `L ⊔ A` is quasiconvex and contains no short element
outside `L`; and it meets a stabiliser in an infinite set only if a translate by `L ⊔ A` of that
stabiliser is `P` or already meets `L` in an infinite set.

## Main results

* `Subgroup.exists_amalgam_bound`
-/

namespace Subgroup

open MulAction SimpleGraph DehnFilling

variable {G : Type*} [Group G] {S : Set G}


/-- The broken line of an element of a join, along with the kind of each of its segments. -/
theorem exists_brokenLine_of_mem_sup (hS : closure S = ⊤) {A P L : Subgroup G} (hAP : A ≤ P)
    (hDA : L ⊓ P ≤ A) {C : ℕ}
    (hangle : ∀ x ∈ P, ∀ t ∈ L, IsShortest S (L ⊓ P) t →
      (mulCayley S).dist 1 x + (mulCayley S).dist 1 t ≤ (mulCayley S).dist 1 (x * t) + C ∧
        (C < (mulCayley S).dist 1 x → ∀ s ∈ L, IsShortest S (L ⊓ P) s⁻¹ →
        (mulCayley S).dist 1 s + (mulCayley S).dist 1 (x * t) ≤
          (mulCayley S).dist 1 (s * (x * t)) + C ∧
        (s ∉ P → IsShortest S (L ⊓ P) s → ∀ x' ∈ P,
          (mulCayley S).dist 1 (x' * s) + (mulCayley S).dist 1 (x * t) ≤
            (mulCayley S).dist 1 (x' * s * (x * t)) + C)))
    (hlong : ∀ x ∈ A, x ∉ L → C < (mulCayley S).dist 1 x) {g : G} (hg : g ∈ L ⊔ A) :
    ∃ (n : ℕ) (X : ℕ → G), 0 < n ∧ X 0 = 1 ∧ X n = g ∧
      (∀ i, i + 2 ≤ n → (mulCayley S).dist (X i) (X (i + 1)) + (mulCayley S).dist (X (i +
        1)) (X (i + 2)) ≤
        (mulCayley S).dist (X i) (X (i + 2)) + C) ∧
      (∀ i, i ≤ n → X i ∈ L ⊔ A) ∧ (∃ s ∈ L, X 1 = s) ∧
      ∀ i, i + 1 < n → ∃ a s, a ∈ A ∧ a ∉ L ∧ s ∈ L ∧ X (i + 2) = X (i + 1) * (a * s) ∧
        (mulCayley S).dist 1 a + (mulCayley S).dist 1 s ≤ (mulCayley S).dist 1 (a * s) + C := by
  classical
  rcases exists_isPieces_of_mem_sup (S := S) hS hDA inf_le_left hg with
    hgL | ⟨s₀, hs₀, hmin₀, l, hl, rfl⟩
  · refine ⟨1, fun i => if i = 0 then 1 else g, one_pos, rfl, by simp,
      fun i hi => absurd hi (by omega), fun i _ => ?_, ⟨g, hgL, by simp⟩,
      fun i hi => absurd hi (by omega)⟩
    dsimp only
    split_ifs
    exacts [one_mem _, le_sup_left (a := L) hgL]
  have hL' : ∀ {a : G}, a ∈ A → a ∉ L ⊓ P → a ∉ L :=
    fun ha haD h => haD ⟨h, hAP ha⟩
  have hchain : List.IsChain (fun p q => (mulCayley S).dist 1 p + (mulCayley S).dist 1 q ≤
    (mulCayley S).dist 1 (p * q) + C)
      (l.map fun p => p.1 * p.2) := by
    clear hg hmin₀ hs₀
    induction hl with
    | last => exact List.isChain_singleton _
    | @cons a s l ha haD hs hsD hmin hmin' hl ih =>
      rcases l with _ | ⟨⟨x, t⟩, l⟩
      · exact absurd rfl hl.ne_nil
      obtain ⟨hx, hxD, ht, htmin⟩ := hl.mem (x, t) (List.mem_cons_self ..)
      refine List.isChain_cons_cons.2 ⟨?_, ih⟩
      exact (((hangle x (hAP hx) t ht htmin).2 (hlong x hx (hL' hx hxD))) s hs hmin').2
        (fun h => hsD ⟨hs, h⟩) hmin a (hAP ha)
  set pl := s₀ :: l.map fun p => p.1 * p.2 with hpl
  have hchain' : List.IsChain (fun p q => (mulCayley S).dist 1 p + (mulCayley S).dist 1 q ≤
    (mulCayley S).dist 1 (p * q) + C) pl := by
    rcases l with _ | ⟨⟨x, t⟩, l⟩
    · exact absurd rfl hl.ne_nil
    obtain ⟨hx, hxD, ht, htmin⟩ := hl.mem (x, t) (List.mem_cons_self ..)
    exact List.isChain_cons_cons.2
      ⟨(((hangle x (hAP hx) t ht htmin).2 (hlong x hx (hL' hx hxD))) s₀ hs₀ hmin₀).1, hchain⟩
  set X : ℕ → G := fun i => (pl.take i).prod with hX
  have hstep : ∀ i (hi : i < pl.length), X (i + 1) = X i * pl[i] :=
    fun i hi => List.prod_take_succ _ i hi
  have hmem : ∀ p ∈ pl, p ∈ L ⊔ A := by
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact le_sup_left (a := L) hs₀
    · obtain ⟨⟨x, t⟩, hxt, rfl⟩ := List.mem_map.1 hp
      exact mul_mem (le_sup_right (b := A) (hl.mem _ hxt).1)
        (le_sup_left (a := L) (hl.mem _ hxt).2.2.1)
  refine ⟨pl.length, X, by simp [pl], by simp [X],
    by show (pl.take pl.length).prod = _; rw [List.take_length]; simp [pl, piecesProd],
    fun i hi => ?_, fun i _ => list_prod_mem fun p hp => hmem p (List.mem_of_mem_take hp),
    ⟨s₀, hs₀, by simp [X, pl]⟩, fun i hi => ?_⟩
  · have h := List.isChain_iff_getElem.1 hchain' i (by omega)
    rw [hstep (i + 1) (by omega), hstep i (by omega), dist_self_mul hS, dist_self_mul hS,
      mul_assoc, dist_self_mul hS]
    exact h
  · have hi' : i < l.length := by simp [pl] at hi; omega
    obtain ⟨hx, hxD, ht, htmin⟩ := hl.mem l[i] (List.getElem_mem hi')
    refine ⟨l[i].1, l[i].2, hx, hL' hx hxD, ht, ?_, (hangle _ (hAP hx) _ ht htmin).1⟩
    rw [hstep (i + 1) (by omega)]
    simp [pl]

/-- The join with a deep piece is quasiconvex. -/
theorem isQuasiconvex_sup_of_brokenLine (hS : closure S = ⊤) {δ : ℕ} {k₀ : ℝ}
    (hδ : ∀ x y z w : G, (mulCayley S).dist x z + (mulCayley S).dist y w ≤
      max ((mulCayley S).dist x y + (mulCayley S).dist z w) ((mulCayley S).dist x w +
      (mulCayley S).dist y z) + δ)
    (hk₀ : (mulCayley S).IsCentredHyperbolic k₀) {A P L : Subgroup G} (hAP : A ≤ P)
    (hDA : L ⊓ P ≤ A) (hA : A.IsQuasiconvex S) (hL : L.IsQuasiconvex S) {C : ℕ}
    (hangle : ∀ x ∈ P, ∀ t ∈ L, IsShortest S (L ⊓ P) t →
      (mulCayley S).dist 1 x + (mulCayley S).dist 1 t ≤ (mulCayley S).dist 1 (x * t) + C ∧
        (C < (mulCayley S).dist 1 x → ∀ s ∈ L, IsShortest S (L ⊓ P) s⁻¹ →
        (mulCayley S).dist 1 s + (mulCayley S).dist 1 (x * t) ≤
          (mulCayley S).dist 1 (s * (x * t)) + C ∧
        (s ∉ P → IsShortest S (L ⊓ P) s → ∀ x' ∈ P,
          (mulCayley S).dist 1 (x' * s) + (mulCayley S).dist 1 (x * t) ≤
            (mulCayley S).dist 1 (x' * s * (x * t)) + C)))
    (hlong : ∀ x ∈ A, x ∉ L → 2 * C + 2 * δ < (mulCayley S).dist 1 x) :
    (L ⊔ A).IsQuasiconvex S := by
  have hG := connected_mulCayley hS
  obtain ⟨κ, hκ⟩ := hL.exists_walk_bound hS
  obtain ⟨μ, hμ⟩ := hA.exists_walk_bound hS
  refine isQuasiconvex_of_walk_bound hk₀ (2 * C + 9 * δ + κ + μ) fun y hy z hz => ?_
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist y z
  refine ⟨p, hp, fun v hv => ?_⟩
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  obtain ⟨hv1, hv2⟩ := p.dist_getVert_of_length_eq_dist hp hG hi
  obtain ⟨n, X, hn, hX0, hXn, hturn, hXJ, ⟨s₀, hs₀, hX1⟩, hseg⟩ :=
    exists_brokenLine_of_mem_sup (S := S) hS hAP hDA hangle
      (fun x hx h => by have := hlong x hx h; omega) (mul_mem (inv_mem hy) hz)
  have hinner : ∀ i, i + 3 ≤ n → C + 2 * δ < (mulCayley S).dist (X (i + 1)) (X (i + 2)) :=
    fun i hi => by
    obtain ⟨a, s, ha, haL, -, hX2, has⟩ := hseg i (by omega)
    have := hlong a ha haL
    rw [hX2, dist_self_mul hS]
    omega
  set v' := y⁻¹ * p.getVert i
  have hv' : (mulCayley S).dist (X 0) v' + (mulCayley S).dist v' (X n) ≤
    (mulCayley S).dist (X 0) (X n) := by
    rw [hX0, hXn, show (1 : G) = y⁻¹ * y from (inv_mul_cancel y).symm,
      dist_mulCayley_mul_left hS, dist_mulCayley_mul_left hS, dist_mulCayley_mul_left hS, hv1, hv2]
    omega
  obtain ⟨j, hj, hnear⟩ := exists_near_segment_of_turn hG hδ hturn hinner hn hv'
  -- every segment follows the join
  obtain ⟨g, hXg, hg⟩ : ∃ g, X (j + 1) = X j * g ∧ ∀ q : (mulCayley S).Walk 1 g,
      q.length = (mulCayley S).dist 1 g → ∀ w ∈ q.support, ∃ r ∈ L ⊔ A, (mulCayley S).dist w r ≤
        2 * δ + κ + μ := by
    rcases j with _ | j
    · refine ⟨s₀, by rw [hX0, one_mul, hX1], fun q hq w hw => ?_⟩
      obtain ⟨r, hr, hd⟩ := hκ 1 (one_mem _) s₀ hs₀ q hq w hw
      exact ⟨r, le_sup_left (a := L) hr, by omega⟩
    obtain ⟨a, s, ha, -, hs, hX2, -⟩ := hseg j (by omega)
    refine ⟨a * s, hX2, fun q hq w hw => ?_⟩
    obtain ⟨m, rfl, hm⟩ := Walk.mem_support_iff_exists_getVert.mp hw
    obtain ⟨hw1, hw2⟩ := q.dist_getVert_of_length_eq_dist hq hG hm
    have h4 := hδ 1 (q.getVert m) (a * s) a
    rw [SimpleGraph.dist_comm (u := a * s) (v := a),
      SimpleGraph.dist_comm (u := q.getVert m) (v := a * s), dist_self_mul hS] at h4
    rw [SimpleGraph.dist_comm (u := q.getVert m) (v := a * s)] at hw2
    by_cases h : (mulCayley S).dist 1 (q.getVert m) + (mulCayley S).dist (q.getVert m) a ≤
      (mulCayley S).dist 1 a + δ
    · obtain ⟨q', hq'⟩ := hG.exists_walk_length_eq_dist 1 a
      obtain ⟨w', hw', hd⟩ := exists_mem_support_dist_le hG hδ q' hq' h
      obtain ⟨r, hr, hd'⟩ := hμ 1 (one_mem _) a ha q' hq' w' hw'
      refine ⟨r, le_sup_right (b := A) hr, (hG.dist_triangle (v := w')).trans ?_⟩
      exact (Nat.add_le_add hd hd').trans (by omega)
    · have h' : (mulCayley S).dist a (q.getVert m) + (mulCayley S).dist (q.getVert m) (a * s) ≤
      (mulCayley S).dist a (a * s) + δ := by
        rw [SimpleGraph.dist_comm (u := a) (v := q.getVert m),
          SimpleGraph.dist_comm (u := q.getVert m) (v := a * s), dist_self_mul hS]
        omega
      obtain ⟨q', hq'⟩ := hG.exists_walk_length_eq_dist 1 s
      let q'' : (mulCayley S).Walk a (a * s) :=
        (q'.map (mulCayleyTranslate S a).toHom).copy (mul_one a) rfl
      obtain ⟨w', hw', hd⟩ := exists_mem_support_dist_le hG hδ q'' (by
        rw [show q''.length = (q'.map (mulCayleyTranslate S a).toHom).length from
          Walk.length_copy .., Walk.length_map, hq', dist_self_mul hS]) h'
      rw [show q''.support = (q'.map (mulCayleyTranslate S a).toHom).support from
        Walk.support_copy .., Walk.support_map, List.mem_map] at hw'
      obtain ⟨w'', hw'', rfl⟩ := hw'
      obtain ⟨r, hr, hd'⟩ := hκ 1 (one_mem _) s hs q' hq' w'' hw''
      refine ⟨a * r, mul_mem (le_sup_right (b := A) ha) (le_sup_left (a := L) hr),
        (hG.dist_triangle (v := a * w'')).trans ?_⟩
      rw [dist_mulCayley_mul_left hS]
      exact (Nat.add_le_add hd hd').trans (by omega)
  obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist 1 g
  let q' : (mulCayley S).Walk (X j) (X (j + 1)) :=
    (q.map (mulCayleyTranslate S (X j)).toHom).copy (mul_one _) hXg.symm
  obtain ⟨w, hw, hvw⟩ := hnear q' (by
    rw [show q'.length = (q.map (mulCayleyTranslate S (X j)).toHom).length from
      Walk.length_copy .., Walk.length_map, hq, hXg, dist_self_mul hS])
  rw [show q'.support = (q.map (mulCayleyTranslate S (X j)).toHom).support from
    Walk.support_copy .., Walk.support_map, List.mem_map] at hw
  obtain ⟨w', hw', rfl⟩ := hw
  obtain ⟨r, hr, hd⟩ := hg q hq w' hw'
  refine ⟨y * (X j * r), mul_mem hy (mul_mem (hXJ j hj.le) hr), ?_⟩
  rw [show p.getVert i = y * v' by simp [v'], dist_mulCayley_mul_left hS]
  refine (hG.dist_triangle (v := X j * w')).trans ?_
  rw [dist_mulCayley_mul_left hS]
  exact (Nat.add_le_add hvw hd).trans (by omega)

variable {α : Type*} [MulAction G α] [Finite (orbitRel.Quotient G α)]

omit [Finite (orbitRel.Quotient G α)] in
/-- A segment with a long middle part in a coset of the join puts the stabiliser among those that
meet `K` in an infinite set. -/
theorem infinite_inf_stabilizer_of_middle (hS : closure S = ⊤) {δ r κ R η : ℕ}
    (hr : ∀ b : α, ∀ u ∈ carrier G b, ∀ h ∈ stabilizer G b, ∀ (η : ℕ) (w : G),
      (mulCayley S).dist 1 w + (mulCayley S).dist w h ≤ (mulCayley S).dist 1 h + η →
        2 * (mulCayley S).dist 1 u + η + 2 * δ < 2 * (mulCayley S).dist 1 w →
      2 * (mulCayley S).dist 1 u + η + 2 * δ < 2 * (mulCayley S).dist w h →
        ∃ y ∈ carrier G b, (mulCayley S).dist w y ≤ η + r)
    {K : Subgroup G} (hκ : ∀ a ∈ K, ∀ b ∈ K, ∀ p : (mulCayley S).Walk a b,
      p.length = (mulCayley S).dist a b → ∀ v ∈ p.support, ∃ x ∈ K, (mulCayley S).dist v x ≤ κ)
    (hR : ∀ b : α, ((K ⊓ stabilizer G b : Subgroup G) : Set G).Finite → ∀ w w' : G,
      (∃ x ∈ K, (mulCayley S).dist w x ≤ 2 * η + r + κ) →
        (∃ y ∈ carrier G b, (mulCayley S).dist w y ≤ 2 * η + r + κ) →
      (∃ x ∈ K, (mulCayley S).dist w' x ≤ 2 * η + r + κ) →
        (∃ y ∈ carrier G b, (mulCayley S).dist w' y ≤ 2 * η + r + κ) →
      (mulCayley S).dist w w' ≤ R)
    {b : α} {u h y k : G} (hu : u ∈ carrier G b) (hh : h ∈ stabilizer G b) (hk : k ∈ K)
    (hend : (mulCayley S).dist 1 (y * k) + (mulCayley S).dist (y * k) h ≤
      (mulCayley S).dist 1 h + η) (horder : (mulCayley S).dist 1 y + (mulCayley S).dist 1 k ≤
      (mulCayley S).dist 1 (y * k) + η)
    {t t' : ℕ} (ht : t + R < t') (ht' : t' ≤ (mulCayley S).dist 1 k)
    (hl : (mulCayley S).dist 1 u + δ + 3 * η + 1 ≤ (mulCayley S).dist 1 y + t)
    (hr' : (mulCayley S).dist 1 u + δ + 4 * η + 1 ≤ (mulCayley S).dist (y * k) h +
      ((mulCayley S).dist 1 k - t')) :
    ((K ⊓ stabilizer G (y⁻¹ • b) : Subgroup G) : Set G).Infinite := by
  intro hfinite
  have hG := connected_mulCayley hS
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist 1 k
  have hnear : ∀ i, t ≤ i → i ≤ t' → (∃ x ∈ K, (mulCayley S).dist (p.getVert i) x ≤ 2 * η + r + κ) ∧
      ∃ x ∈ carrier G (y⁻¹ • b), (mulCayley S).dist (p.getVert i) x ≤ 2 * η + r + κ := by
    intro i hti hit
    obtain ⟨h1, h2⟩ := p.dist_getVert_of_length_eq_dist hp hG (i := i) (by omega)
    obtain ⟨x, hx, hdx⟩ := hκ 1 (one_mem _) k hk p hp _ (p.getVert_mem_support i)
    refine ⟨⟨x, hx, by omega⟩, ?_⟩
    set w := y * p.getVert i with hw
    have hyw : (mulCayley S).dist y w = i := by rw [hw, dist_self_mul hS, h1]
    have hwk : (mulCayley S).dist w (y * k) = (mulCayley S).dist 1 k - i := by
      rw [hw, dist_mulCayley_mul_left hS]
      omega
    have e1 := hG.dist_triangle (u := 1) (v := y) (w := w)
    have e2 := hG.dist_triangle (u := w) (v := y * k) (w := h)
    have e3 := hG.dist_triangle (u := 1) (v := w) (w := y * k)
    have e4 := hG.dist_triangle (u := 1) (v := w) (w := h)
    obtain ⟨z, hz, hdz⟩ := hr b u hu h hh (2 * η) w (by omega) (by omega) (by omega)
    refine ⟨y⁻¹ * z, by rw [carrier_smul]; exact Set.smul_mem_smul_set hz, ?_⟩
    rw [← dist_mulCayley_mul_left hS y, mul_inv_cancel_left]
    exact hdz.trans (by omega)
  have hle := hR _ hfinite _ _ (hnear t le_rfl (by omega)).1 (hnear t le_rfl (by omega)).2
    (hnear t' (by omega) le_rfl).1 (hnear t' (by omega) le_rfl).2
  obtain ⟨h1, -⟩ := p.dist_getVert_of_length_eq_dist hp hG (i := t) (by omega)
  obtain ⟨h2, -⟩ := p.dist_getVert_of_length_eq_dist hp hG (i := t') (by omega)
  have := hG.dist_triangle (u := 1) (v := p.getVert t) (w := p.getVert t')
  omega

/-- **Enlarging by a deep piece.** For a quasiconvex `L` missing `g` and a point `a` of an almost
malnormal family there is `M` such that for a subgroup `A` of finite index of the stabiliser of
`a` that contains the common part with `L` and has no element of length at most `M` outside `L`,
the join `L ⊔ A` is quasiconvex, misses `g`, and meets a stabiliser in an infinite set only if a
translate of it is that of `a` or meets `L` in an infinite set. -/
theorem exists_amalgam_bound (hG : Group.IsWordHyperbolic G) (hS : closure S = ⊤) (hfin : S.Finite)
    (hqc : ∀ a : α, (stabilizer G a).IsQuasiconvex S)
    (hmal : ∀ a b : α, a ≠ b → ((stabilizer G a ⊓ stabilizer G b : Subgroup G) : Set G).Finite)
    {L : Subgroup G} (hL : L.IsQuasiconvex S) {g : G} (hg : g ∉ L) (a : α) :
    ∃ M : ℕ, ∀ A : Subgroup G, A ≤ stabilizer G a → L ⊓ stabilizer G a ≤ A →
      A.relIndex (stabilizer G a) ≠ 0 → (∀ x ∈ A, x ∉ L → M < (mulCayley S).dist 1 x) →
      (L ⊔ A).IsQuasiconvex S ∧ g ∉ L ⊔ A ∧
      ∀ b : α, (((L ⊔ A) ⊓ stabilizer G b : Subgroup G) : Set G).Infinite →
        ∃ y ∈ L ⊔ A, y⁻¹ • b = a ∨
          ((L ⊓ stabilizer G (y⁻¹ • b) : Subgroup G) : Set G).Infinite := by
  have hc := connected_mulCayley hS
  obtain ⟨δ₀, -, hδ₀⟩ := DehnFilling.exists_fourPoint_wordMetric hG hS hfin
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ, ∀ x y z w : G,
      (mulCayley S).dist x z + (mulCayley S).dist y w ≤ max ((mulCayley S).dist x y +
        (mulCayley S).dist z w) ((mulCayley S).dist x w + (mulCayley S).dist y z) + δ :=
    ⟨⌈δ₀⌉₊, fun x y z w => by
      exact_mod_cast (hδ₀ x y z w).trans (add_le_add le_rfl (Nat.le_ceil δ₀))⟩
  obtain ⟨k₀, hk₀⟩ := exists_isCentredHyperbolic_mulCayley hG hfin hS
  obtain ⟨C, hδC, hangle⟩ := exists_piece_angle hS hfin hδ (hqc a) (hmal a) hL
  obtain ⟨r, hr⟩ := exists_near_carrier hS hδ hqc
  obtain ⟨κ, hκ⟩ := hL.exists_walk_bound hS
  obtain ⟨μ, hμ⟩ := (hqc a).exists_walk_bound hS
  set η := 3 * C + 3 * δ with hη
  obtain ⟨R₁, hR₁⟩ := exists_dist_le_of_finite_inf (α := α) hS hfin L (2 * η + r + κ)
  obtain ⟨R₂, hR₂⟩ :=
    exists_dist_le_of_finite_inf (α := α) hS hfin (stabilizer G a) (2 * η + r + μ)
  refine ⟨(mulCayley S).dist 1 g + 4 * C + 4 * δ + R₁ + R₂ + 1, fun A hAP hDA hidx hlong => ?_⟩
  have hlong' : ∀ x ∈ A, x ∉ L → C < (mulCayley S).dist 1 x := fun x hx h => by
    have := hlong x hx h; omega
  have hinner : ∀ (n : ℕ) (X : ℕ → G), (∀ i, i + 1 < n → ∃ a s, a ∈ A ∧ a ∉ L ∧ s ∈ L ∧
      X (i + 2) = X (i + 1) * (a * s) ∧ (mulCayley S).dist 1 a + (mulCayley S).dist 1 s ≤
        (mulCayley S).dist 1 (a * s) + C) →
      ∀ i, i + 1 < n → C + 3 * δ + 1 < (mulCayley S).dist (X (i + 1)) (X (i + 2)) :=
        fun n X hseg i hi => by
    obtain ⟨x, s, hx, hxL, -, hX2, has⟩ := hseg i hi
    have := hlong x hx hxL
    rw [hX2, dist_self_mul hS]
    omega
  refine ⟨isQuasiconvex_sup_of_brokenLine hS hδ hk₀ hAP hDA
    ((hqc a).of_relIndex_ne_zero hS hk₀ hAP hidx) hL hangle
    (fun x hx h => by have := hlong x hx h; omega), fun hgJ => ?_, fun b hb => ?_⟩
  · obtain ⟨n, X, hn, hX0, hXn, hturn, -, ⟨s₀, hs₀, hX1⟩, hseg⟩ :=
      exists_brokenLine_of_mem_sup (S := S) hS hAP hDA hangle hlong' hgJ
    by_cases h1 : n = 1
    · subst h1
      rw [hX1] at hXn
      exact hg (hXn ▸ hs₀)
    have h := dist_segment_le_of_turn hδ hturn (n := n)
      (fun i hi => by have := hinner n X hseg i (by omega); omega) (i := 0) (by omega)
    obtain ⟨x, s, hx, hxL, -, hX2, has⟩ := hseg 0 (by omega)
    have := hlong x hx hxL
    rw [hX0, hXn, hX2, dist_self_mul hS] at h
    omega
  obtain ⟨u, hu⟩ := carrier_nonempty (G := G) b
  set N := (mulCayley S).dist 1 u + δ + 4 * η + 1 with hN
  set B := 2 * N + R₁ + R₂ + 1 with hB
  set n₀ := 2 * N + 2 * η + 7 with hn₀
  obtain ⟨h, ⟨hhJ, hhb⟩, hhlong⟩ : ∃ h ∈ (L ⊔ A) ⊓ stabilizer G b, 2 * n₀ * B <
    (mulCayley S).dist 1 h := by
    by_contra hall
    push Not at hall
    exact hb ((finite_setOf_dist_mulCayley_le hS hfin 1 _).subset hall)
  obtain ⟨n, X, hn, hX0, hXn, hturn, hXJ, ⟨s₀, hs₀, hX1⟩, hseg⟩ :=
    exists_brokenLine_of_mem_sup (S := S) hS hAP hDA hangle hlong' hhJ
  have hlong3 : ∀ i, i + 3 ≤ n → C + 2 * δ < (mulCayley S).dist (X (i + 1)) (X (i + 2)) :=
    fun i hi => by
    have := hinner n X hseg i (by omega); omega
  have hbet : ∀ i ≤ n, (mulCayley S).dist 1 (X i) + (mulCayley S).dist (X i) h ≤
    (mulCayley S).dist 1 h + (C + 2 * δ) := fun i hi => by
    simpa [hX0, hXn] using dist_corner_le_of_turn hδ hturn hlong3 hi
  have hord : ∀ i, i + 1 ≤ n → (mulCayley S).dist 1 (X i) + (mulCayley S).dist (X i) (X (i +
    1)) ≤ (mulCayley S).dist 1 (X (i + 1)) + (C + δ) := by
    rintro (_ | i) hi
    · simp [hX0]
    · simpa [hX0] using dist_add_dist_succ_le_of_turn hδ hturn hlong3 i hi
  -- the two parts of a segment
  have hsplit : ∀ i, i + 1 < n → ∃ x s, x ∈ A ∧ x ∉ L ∧ s ∈ L ∧
      X (i + 2) = X (i + 1) * x * s ∧
      (mulCayley S).dist (X (i + 1)) (X (i + 2)) ≤ (mulCayley S).dist 1 x + (mulCayley S).dist 1 s ∧
      (mulCayley S).dist 1 (X (i + 1) * x) + (mulCayley S).dist (X (i + 1) * x) h ≤
        (mulCayley S).dist 1 h + η ∧
      (mulCayley S).dist 1 (X (i + 1)) + (mulCayley S).dist 1 x ≤
        (mulCayley S).dist 1 (X (i + 1) * x) + η ∧
      (mulCayley S).dist 1 (X (i + 1) * x) + (mulCayley S).dist 1 s ≤
        (mulCayley S).dist 1 (X (i + 1) * x * s) + η ∧
      (mulCayley S).dist (X (i + 2)) h ≤ (mulCayley S).dist (X (i + 1) * x) h + η := by
    intro i hi
    obtain ⟨x, s, hx, hxL, hs, hX2, has⟩ := hseg i hi
    refine ⟨x, s, hx, hxL, hs, by rw [hX2, mul_assoc], ?_⟩
    have e1 := hc.dist_triangle (u := 1) (v := x) (w := x * s)
    have e2 := hc.dist_triangle (u := 1) (v := X (i + 1)) (w := X (i + 1) * x)
    have e3 := hc.dist_triangle (u := 1) (v := X (i + 1) * x) (w := X (i + 1) * x * s)
    have e4 := hc.dist_triangle (u := X (i + 1) * x) (v := X (i + 1) * x * s) (w := h)
    have e5 := hc.dist_triangle (u := X (i + 1)) (v := X (i + 1) * x) (w := h)
    have hXX : X (i + 2) = X (i + 1) * x * s := by rw [hX2, mul_assoc]
    have h1 := hord (i + 1) (by omega)
    have h2 := hbet (i + 2) (by omega)
    have h3 := dist_add_dist_end_le_of_turn hδ hturn hlong3 (i := i + 1) (by omega)
    simp only [show i + 1 + 1 = i + 2 from rfl, hXn] at h1 h3
    have h4 : (mulCayley S).dist (X (i + 1)) (X (i + 1) * x * s) =
      (mulCayley S).dist 1 (x * s) := by
      rw [mul_assoc, dist_self_mul hS]
    rw [dist_self_mul hS] at e1 e2 e3 e4 e5
    rw [hXX, h4] at h1 h3 ⊢
    rw [hXX] at h2
    omega
  by_cases hbig : n₀ ≤ n
  · -- a middle segment lies in a translate of the stabiliser of `a`
    have hfromStart : ∀ i, i + 1 ≤ n → i ≤ (mulCayley S).dist 1 (X i) + 1 := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        intro hi
        rcases i with _ | i
        · omega
        have := ih (by omega)
        have := hord (i + 1) (by omega)
        have := hinner n X hseg i (by omega)
        simp only [show i + 1 + 1 = i + 2 from rfl] at *
        omega
    have htoEnd : ∀ m, m + 1 ≤ n → m ≤ (mulCayley S).dist (X (n - m)) h + 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        intro hm
        rcases m with _ | m
        · omega
        have := ih (by omega)
        have h3 := dist_add_dist_end_le_of_turn hδ hturn hlong3 (i := n - (m + 2)) (by omega)
        have h5 := hinner n X hseg (n - (m + 3)) (by omega)
        simp only [hXn, show m + 1 + 1 = m + 2 from rfl,
          show n - (m + 2) + 1 = n - (m + 1) by omega,
          show n - (m + 3) + 1 = n - (m + 2) by omega,
          show n - (m + 3) + 2 = n - (m + 1) by omega] at *
        omega
    obtain ⟨x, s, hx, hxL, -, hX2, -, hend, hordx, -, hfar⟩ := hsplit (N + 1) (by omega)
    have h1 := hfromStart (N + 2) (by omega)
    have h2 := htoEnd (n - (N + 3)) (by omega)
    rw [show n - (n - (N + 3)) = N + 3 by omega] at h2
    have hxlong := hlong x hx hxL
    simp only [show N + 1 + 1 = N + 2 from rfl, show N + 1 + 2 = N + 3 from rfl] at *
    have hinf := infinite_inf_stabilizer_of_middle hS hr hμ hR₂ hu hhb (hAP hx) hend hordx
      (t := 0) (t' := (mulCayley S).dist 1 x) (by omega) le_rfl (by omega) (by omega)
    refine ⟨X (N + 2), hXJ _ (by omega), Or.inl ?_⟩
    by_contra hne
    exact hinf (hmal _ _ (Ne.symm hne))
  -- otherwise some part of a segment is long
  obtain hsmall | ⟨y, hy, K, hK⟩ : (∀ i, i ≤ n → (mulCayley S).dist 1 (X i) ≤ 2 * B * i) ∨
      ∃ y ∈ L ⊔ A, ∃ K : Subgroup G, (K = L ∨ K = stabilizer G a) ∧
        ∃ k ∈ K, (mulCayley S).dist 1 (y * k) + (mulCayley S).dist (y * k) h ≤
          (mulCayley S).dist 1 h + η ∧
          (mulCayley S).dist 1 y + (mulCayley S).dist 1 k ≤ (mulCayley S).dist 1 (y * k) + η ∧
            B < (mulCayley S).dist 1 k := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hcon, hno⟩ := hcon
    obtain ⟨i, hi, hgt⟩ := hcon
    have hall : ∀ j, j ≤ n → (mulCayley S).dist 1 (X j) ≤ 2 * B * j := by
      intro j
      induction j with
      | zero => simp [hX0]
      | succ j ih =>
        intro hj
        have hstep : (mulCayley S).dist (X j) (X (j + 1)) ≤ 2 * B := by
          rcases j with _ | j
          · have h1 := hno 1 (one_mem _) L (Or.inl rfl) s₀ hs₀
              (by rw [one_mul, ← hX1]; exact (hbet 1 (by omega)).trans (by omega))
              (by simp)
            simp only [zero_add]
            rw [hX0, hX1]
            omega
          obtain ⟨x, s, hx, -, hs, hX2, hlen, hend, hordx, hords, -⟩ := hsplit j (by omega)
          have h1 := hno _ (hXJ (j + 1) (by omega)) (stabilizer G a) (Or.inr rfl) x (hAP hx)
            hend hordx
          have h2 := hno _ (mul_mem (hXJ (j + 1) (by omega)) (le_sup_right (b := A) hx)) L
            (Or.inl rfl) s hs (by rw [← hX2]; exact (hbet _ (by omega)).trans (by omega)) hords
          show (mulCayley S).dist (X (j + 1)) (X (j + 2)) ≤ 2 * B
          omega
        have := hc.dist_triangle (u := 1) (v := X j) (w := X (j + 1))
        have := ih (by omega)
        rw [Nat.mul_succ]
        omega
    exact absurd (hall i hi) (not_le.2 hgt)
  · have h1 := hsmall n le_rfl
    rw [hXn] at h1
    have h2 : 2 * B * n ≤ 2 * n₀ * B := by
      calc 2 * B * n ≤ 2 * B * n₀ := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * n₀ * B := by ring
    omega
  obtain ⟨hK', k, hk, hend, hordk, hkB⟩ := hK
  rcases hK' with rfl | rfl
  · exact ⟨y, hy, Or.inr (infinite_inf_stabilizer_of_middle hS hr hκ hR₁ hu hhb hk hend hordk
      (t := N) (t' := N + R₁ + 1) (by omega) (by omega) (by omega) (by omega))⟩
  · refine ⟨y, hy, Or.inl ?_⟩
    by_contra hne
    exact infinite_inf_stabilizer_of_middle hS hr hμ hR₂ hu hhb hk hend hordk
      (t := N) (t' := N + R₂ + 1) (by omega) (by omega) (by omega) (by omega)
      (hmal _ _ (Ne.symm hne))

end Subgroup
