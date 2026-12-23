import Canon.Lemmas.GarsideBaxter.CATZero.ChainShortening
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The theorem of Cartan and Hadamard

A complete, simply connected length space in which small triangles satisfy the midpoint
inequality is geodesic and satisfies it everywhere.  Geodesics are found as straightened chains:
a homotopy, cut into a fine grid, shows that all straightened chains with the same ends are
equally long, so as long as the distance of their ends.  The inequality for a short side follows
by comparing two chains through the quadrilateral inequality; doubling gives it for all sides.

* `GarsideBaxter.CATZero.IsFixedChain.mul_dist_eq`: straightened chains are as long as the
  distance of their ends.
* `GarsideBaxter.CATZero.exists_isGeodesic`, `GarsideBaxter.CATZero.isMidpointCN`: the theorem.
* `GarsideBaxter.CATZero.isCATZero_of_locallyCN`: so such a space is CAT(0).
-/

open Set EMetric
open scoped unitInterval

namespace GarsideBaxter.CATZero

variable {X : Type*} [MetricSpace X] {r s : ℝ} {N : ℕ} {g : ℕ → X} {x y z m : X}

/-- Any two points are joined by fine chains hardly longer than their distance. -/
def HasShortChains (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (c : ℕ → X), c 0 = x ∧ c N = y ∧
    (∀ i < N, dist (c i) (c (i + 1)) ≤ ε) ∧
      ∑ i ∈ Finset.range N, dist (c i) (c (i + 1)) ≤ dist x y + ε

/-- **The curve through a fixed chain.** It is a geodesic on each window as long as a step. -/
theorem IsFixedChain.exists_curve (hX : IsLocallyCN X r) (h : IsFixedChain N g)
    (hf : IsFine s N g) (hs : s < r) :
    ∃ P : ℝ → X, (∀ i ≤ N, P (i * dist (g 0) (g 1)) = g i) ∧
      ∀ u v, 0 ≤ u → u ≤ v → v ≤ N * dist (g 0) (g 1) → v - u ≤ dist (g 0) (g 1) →
        dist (P u) (P v) = v - u := by
  set a := dist (g 0) (g 1)
  have ha : 0 ≤ a := dist_nonneg
  suffices key : ∀ n ≤ N, ∃ P : ℝ → X, (∀ i ≤ n, P (i * a) = g i) ∧
      ∀ u v, 0 ≤ u → u ≤ v → v ≤ n * a → v - u ≤ a → dist (P u) (P v) = v - u from key N le_rfl
  intro n hn
  induction n with
  | zero =>
    refine ⟨fun _ => g 0, fun i hi => by rw [Nat.le_zero.1 hi], fun u v hu huv hv _ => ?_⟩
    simp only [CharP.cast_eq_zero, zero_mul] at hv
    rw [dist_self]
    linarith
  | succ n ih =>
    obtain ⟨P, hP, hwin⟩ := ih (by omega)
    obtain ⟨γ, L, hγ⟩ := hX.exists_geodesic (g n) (g (n + 1))
      ((hf n (by omega)).trans_lt hs)
    obtain rfl : L = a := (length_eq_dist hγ).trans (h.dist_eq (by omega))
    have hj : P (n * a) = γ 0 := (hP n le_rfl).trans hγ.2.1.symm
    have hold : ∀ u ≤ (n : ℝ) * a, concat P (n * a) γ u = P u := fun u hu => concat_of_le hu
    refine ⟨concat P (n * a) γ, fun i hi => ?_, fun u v hu huv hv hva => ?_⟩
    · rcases Nat.lt_or_ge n i with hi' | hi'
      · obtain rfl : i = n + 1 := by omega
        rw [concat_of_ge hj (by push_cast; linarith), Nat.cast_succ, add_one_mul,
          add_sub_cancel_left, hγ.2.2.1]
      · rw [hold _ (mul_le_mul_of_nonneg_right (by exact_mod_cast hi') ha), hP i hi']
    push_cast at hv
    rcases le_total v (n * a) with hvn | hvn
    · rw [hold u (huv.trans hvn), hold v hvn, hwin u v hu huv hvn hva]
    rcases le_total (n * a) u with hun | hun
    · rw [concat_of_ge hj hun, concat_of_ge hj hvn,
        dist_geodesic hγ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩, abs_sub_comm,
        abs_of_nonneg (by linarith)]
      ring
    -- the window crosses the join
    rcases n with _ | k
    · simp only [CharP.cast_eq_zero, zero_mul] at hun hvn ⊢
      obtain rfl : u = 0 := le_antisymm hun hu
      rw [concat_of_ge (by simpa using hj) le_rfl, concat_of_ge (by simpa using hj) hvn,
        sub_zero, sub_zero,
        dist_geodesic hγ ⟨le_rfl, ha⟩ ⟨hvn, by linarith⟩, zero_sub, abs_neg, abs_of_nonneg hvn]
    push_cast at hj hun hvn hv hwin ⊢
    have hk : 0 ≤ (k : ℝ) * a := by positivity
    have hpre : IsGeodesic (fun t => P (k * a + t)) a (g k) (g (k + 1)) := by
      refine isGeodesic_of_dist_le ha (by simpa using hP k (by omega)) ?_ (fun p q hp hpq hq => ?_)
        (h.dist_eq (by omega)).ge
      · simpa [add_one_mul] using hP (k + 1) le_rfl
      · rw [hwin _ _ (by linarith) (by linarith) (by linarith) (by linarith)]
        linarith
    have hmid := h k (by omega)
    have hc := isGeodesic_concat hpre hγ (by linarith [hmid.1, h.dist_eq (i := k) (by omega)])
    have hd := dist_geodesic hc (s := u - k * a) (t := v - k * a)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    rw [concat_of_le (by linarith), concat_of_ge (by simpa using
      (hpre.2.2.1.trans hγ.2.1.symm)) (by linarith)] at hd
    rw [concat_of_le hun, concat_of_ge hj hvn]
    simp only [add_sub_cancel] at hd
    rw [show v - (k + 1) * a = v - k * a - a by ring, hd, abs_sub_comm,
      abs_of_nonneg (by linarith)]
    ring

/-- A curve as in `IsFixedChain.exists_curve` is everywhere of speed at most one. -/
theorem dist_le_of_windows {P : ℝ → X} {a L : ℝ} {n : ℕ} (ha : 0 ≤ a) (hn : L ≤ n * a)
    (hwin : ∀ u v, 0 ≤ u → u ≤ v → v ≤ L → v - u ≤ a → dist (P u) (P v) = v - u)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ L) : dist (P u) (P v) ≤ v - u := by
  suffices key : ∀ k : ℕ, ∀ v, u ≤ v → v ≤ L → v - u ≤ k * a → dist (P u) (P v) ≤ v - u from
    key n v huv hv (by linarith)
  intro k
  induction k with
  | zero =>
    intro v huv _ hk
    simp only [CharP.cast_eq_zero, zero_mul] at hk
    obtain rfl : v = u := by linarith
    simp
  | succ k ih =>
    intro v huv hv hk
    push_cast at hk
    rcases le_total (v - u) a with hva | hva
    · exact (hwin u v hu huv hv hva).le
    have h1 := ih (v - a) (by linarith) (by linarith) (by linarith)
    have h2 := hwin (v - a) v (by linarith) (by linarith) hv (by linarith)
    linarith [dist_triangle (P u) (P (v - a)) (P v)]

/-- Equally spaced points of a curve as in `IsFixedChain.exists_curve` form a fixed chain. -/
theorem isFixedChain_sample {P : ℝ → X} {a b L : ℝ} {M : ℕ}
    (hwin : ∀ u v, 0 ≤ u → u ≤ v → v ≤ L → v - u ≤ a → dist (P u) (P v) = v - u)
    (hb : 0 ≤ b) (hba : 2 * b ≤ a) (hbs : b ≤ s) (hM : M * b ≤ L) :
    IsFixedChain M (fun j => P (j * b)) ∧ IsFine s M fun j => P (j * b) := by
  have key : ∀ j l : ℕ, l ≤ 2 → j + l ≤ M → dist (P (j * b)) (P ((j + l : ℕ) * b)) = l * b := by
    intro j l hl hjl
    have h1 : ((j + l : ℕ) : ℝ) * b ≤ M * b :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hjl) hb
    have h2 : (l : ℝ) * b ≤ 2 * b := mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hb
    rw [hwin _ _ (by positivity) (by push_cast; linarith [show 0 ≤ (l : ℝ) * b by positivity])
      (by linarith) (by push_cast; linarith)]
    push_cast
    ring
  refine ⟨fun j hj => ⟨?_, ?_⟩, fun j hj => ?_⟩
  · rw [key j 1 (by omega) (by omega), key j 2 le_rfl (by omega)]
    norm_num
  · rw [show j + 2 = j + 1 + 1 from rfl, key (j + 1) 1 (by omega) (by omega),
      show j + 1 + 1 = j + 2 from rfl, key j 2 le_rfl (by omega)]
    norm_num
  · rw [key j 1 (by omega) (by omega)]
    simpa using hbs

/-- A curve as in `IsFixedChain.exists_curve` is continuous. -/
theorem continuousOn_of_windows {P : ℝ → X} {a L : ℝ}
    (h0 : a = 0 → L = 0) (ha : 0 ≤ a)
    (hwin : ∀ u v, 0 ≤ u → u ≤ v → v ≤ L → v - u ≤ a → dist (P u) (P v) = v - u) :
    ContinuousOn P (Icc 0 L) := by
  refine Metric.continuousOn_iff.2 fun u hu ε hε => ?_
  rcases ha.eq_or_lt with ha' | ha'
  · refine ⟨1, one_pos, fun v hv _ => ?_⟩
    have hL := h0 ha'.symm
    rw [show v = u by linarith [hv.1, hv.2, hu.1, hu.2], dist_self]
    exact hε
  refine ⟨min ε a, lt_min hε ha', fun v hv hvu => ?_⟩
  rw [Real.dist_eq, lt_min_iff] at hvu
  rcases le_total v u with huv | huv
  · rw [hwin v u hv.1 huv hu.2 (by linarith [abs_le.1 hvu.2.le])]
    linarith [abs_le.1 hvu.1.le, abs_lt.1 hvu.1]
  · rw [dist_comm, hwin u v hu.1 huv hv.2 (by linarith [abs_le.1 hvu.2.le])]
    linarith [abs_lt.1 hvu.1]

variable [CompleteSpace X] [SimplyConnectedSpace X]

/-- Fixed chains with the same ends are equally long. -/
theorem IsFixedChain.mul_dist_unique (hX : IsLocallyCN X r) (hs : 8 * s < r) (hs0 : 0 < s)
    {N' : ℕ} {g' : ℕ → X} (hN : 0 < N) (hN' : 0 < N') (h : IsFixedChain N g) (hf : IsFine s N g)
    (h' : IsFixedChain N' g') (hf' : IsFine s N' g') (h0 : g 0 = g' 0) (hl : g N = g' N') :
    N * dist (g 0) (g 1) = N' * dist (g' 0) (g' 1) := by
  obtain ⟨P, hP, hPw⟩ := h.exists_curve hX hf (by linarith)
  obtain ⟨P', hP', hPw'⟩ := h'.exists_curve hX hf' (by linarith)
  set a := dist (g 0) (g 1)
  set a' := dist (g' 0) (g' 1)
  have ha : 0 ≤ a := dist_nonneg
  have ha' : 0 ≤ a' := dist_nonneg
  have hP0 : P 0 = g 0 := by simpa using hP 0 (Nat.zero_le N)
  have hP0' : P' 0 = g' 0 := by simpa using hP' 0 (Nat.zero_le N')
  let p : Path (g 0) (g N) :=
    { toFun := fun t => P ((t : ℝ) * (N * a))
      continuous_toFun := (continuousOn_of_windows (by intro h; simp [h]) ha hPw).comp_continuous
        (by fun_prop) fun t => ⟨by have := t.2.1; positivity,
          mul_le_of_le_one_left (by positivity) t.2.2⟩
      source' := by simpa using hP0
      target' := by simpa using hP N le_rfl }
  let p' : Path (g 0) (g N) :=
    { toFun := fun t => P' ((t : ℝ) * (N' * a'))
      continuous_toFun := (continuousOn_of_windows (by intro h; simp [h]) ha' hPw').comp_continuous
        (by fun_prop) fun t => ⟨by have := t.2.1; positivity,
          mul_le_of_le_one_left (by positivity) t.2.2⟩
      source' := by simpa [h0] using hP0'
      target' := by simpa [hl] using hP' N' le_rfl }
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic p p'
  obtain ⟨δ, hδ, hH⟩ :=
    Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous H.continuous) s hs0
  obtain ⟨k, hk⟩ := exists_nat_gt (max 2 (1 / δ))
  rw [max_lt_iff] at hk
  have hk2 : 2 ≤ k := by exact_mod_cast hk.1.le
  set M := N * N' * k with hMdef
  have hM : 0 < M := by positivity
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hMk : (k : ℝ) ≤ M := by
    exact_mod_cast Nat.le_mul_of_pos_left k (Nat.mul_pos hN hN')
  let t : ℕ → I := fun i => Set.projIcc 0 1 zero_le_one ((i : ℝ) / M)
  have ht : ∀ i, i ≤ M → (t i : ℝ) = i / M := fun i hi => by
    have : (i : ℝ) / M ≤ 1 := (div_le_one hMR).2 (by exact_mod_cast hi)
    simp only [t, Set.projIcc_of_mem _ (⟨by positivity, this⟩ : (i : ℝ) / M ∈ Icc (0 : ℝ) 1)]
  have ht0 : t 0 = 0 := Subtype.ext (by rw [ht 0 (Nat.zero_le M)]; simp)
  have htM : t M = 1 := Subtype.ext (by rw [ht M le_rfl, div_self hMR.ne']; rfl)
  have htd : ∀ i, i < M → dist (t i) (t (i + 1)) < δ := fun i hi => by
    rw [Subtype.dist_eq, ht i hi.le, ht (i + 1) hi, Real.dist_eq]
    push_cast
    rw [add_div, sub_add_cancel_left, abs_neg, abs_of_pos (by positivity)]
    rw [div_lt_iff₀ hMR]
    have := (div_lt_iff₀ hδ).1 hk.2
    nlinarith
  -- the rows of the grid
  let c : ℕ → ℕ → X := fun j i => H (t j, t i)
  have hc : ∀ j, IsFine s M (c j) := fun j i hi => (hH (by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact htd i hi)).le
  choose G hG using fun j => hX.exists_straightens hs hs0.le (hc j)
  have hrow : ∀ j < M, ∀ i ≤ M, G j i = G (j + 1) i := fun j hj i hi =>
    (hG j).eq_of_close hX hs hs0.le (hc j) (hc _) (hG (j + 1)) (by simp [c, ht0])
      (by simp [c, htM])
      (fun i _ => by
        have := hH (a := (t j, t i)) (b := (t (j + 1), t i))
          (by rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact htd j hj)
        linarith) hi
  have hall : ∀ j ≤ M, ∀ i ≤ M, G 0 i = G j i := by
    intro j hj
    induction j with
    | zero => exact fun i _ => rfl
    | succ j ih => exact fun i hi => (ih (by omega) i hi).trans (hrow j hj i hi)
  -- the first and the last row are samples of the two curves
  have hside : ∀ (Q : ℝ → X) (n : ℕ) (b : ℝ) (j : ℕ), 0 < n → 0 ≤ b → b ≤ s →
      n * k ≤ M → (∀ u v, 0 ≤ u → u ≤ v → v ≤ n * b → v - u ≤ b → dist (Q u) (Q v) = v - u) →
      (∀ i ≤ M, c j i = Q (i * (n * b / M))) →
        dist (G j 0) (G j 1) = n * b / M := by
    intro Q n b j hn hb hbs hnk hQ hci
    have hnkR : (n : ℝ) * k ≤ M := by exact_mod_cast hnk
    have h2 : 2 * (n * b / M) ≤ b := by
      rw [← mul_div_assoc, div_le_iff₀ hMR]
      nlinarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ k by exact_mod_cast hk2)
        (by positivity : 0 ≤ (n : ℝ) * b)]
    have hstep : 0 ≤ n * b / M := by positivity
    have hsM : (M : ℝ) * (n * b / M) = n * b := by field_simp
    obtain ⟨hq, hqf⟩ := isFixedChain_sample (s := s) (M := M) hQ hstep h2 (by linarith) hsM.le
    have hlim : ∀ i ≤ M, G j i = Q (i * (n * b / M)) := fun i hi =>
      (hG j).eq_of_close hX hs hs0.le (hc j) hqf (hX.straightens_self hs hs0.le hqf hq)
        (hci 0 (Nat.zero_le M)) (hci M le_rfl)
        (fun i hi => by rw [hci i hi, dist_self]; positivity) hi
    rw [hlim 0 (Nat.zero_le M), hlim 1 hM]
    change dist (Q _) (Q _) = _
    rw [hQ _ _ (by simp) (by simpa using hstep) (by
      calc ((1 : ℕ) : ℝ) * (n * b / M) ≤ M * (n * b / M) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hM) hstep
        _ = n * b := hsM) (by push_cast; linarith)]
    simp
  have e := hside P N a 0 hN ha (hf 0 hN)
    (by rw [hMdef, mul_comm N N', mul_assoc]; exact Nat.le_mul_of_pos_left _ hN')
    hPw fun i hi => by
      change H (t 0, t i) = _
      rw [ht0, H.apply_zero]
      change P _ = _
      rw [ht i hi]
      congr 1
      ring
  have e' := hside P' N' a' M hN' ha' (hf' 0 hN')
    (by rw [hMdef, mul_assoc]; exact Nat.le_mul_of_pos_left _ hN)
    hPw' fun i hi => by
      change H (t M, t i) = _
      rw [htM, H.apply_one]
      change P' _ = _
      rw [ht i hi]
      congr 1
      ring
  rw [← hall M le_rfl 0 (Nat.zero_le M), ← hall M le_rfl 1 hM, e] at e'
  field_simp at e'
  exact e'

/-- **A fixed chain is as long as the distance of its ends.** -/
theorem IsFixedChain.mul_dist_eq (hX : IsLocallyCN X r) (hs : 8 * s < r) (hs0 : 0 < s)
    (hch : HasShortChains X) (h : IsFixedChain N g) (hf : IsFine s N g) :
    N * dist (g 0) (g 1) = dist (g 0) (g N) := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) ?_
  · obtain ⟨n, c, hc0, hcn, hc, hsum⟩ := hch (g 0) (g N) (min ε s) (lt_min hε hs0)
    have hcs : IsFine s n c := fun i hi => (hc i hi).trans (min_le_right _ _)
    obtain ⟨G, hG⟩ := hX.exists_straightens hs hs0.le hcs
    rcases n.eq_zero_or_pos with rfl | hn
    · -- the ends coincide
      have hxy : g N = g 0 := hcn.symm.trans hc0
      have hconst : IsFixedChain 1 (fun _ : ℕ => g 0) := fun i hi => absurd hi (by omega)
      rw [IsFixedChain.mul_dist_unique hX hs hs0 hN one_pos h hf hconst
        (fun i _ => by simpa using hs0.le) rfl hxy]
      simp [hxy, hε.le]
    rw [IsFixedChain.mul_dist_unique hX hs hs0 hN hn h hf (hG.isFixedChain hX hs hs0.le hcs)
      (hG.isFine hX hs hs0.le hcs) (by rw [hG.zero, hc0]) (by rw [hG.last, hcn])]
    exact (hG.sum_le hX hs hs0.le hcs).trans (hsum.trans (add_le_add le_rfl (min_le_left _ _)))
  · obtain ⟨P, hP, hwin⟩ := h.exists_curve hX hf (by linarith)
    have := dist_le_of_windows (u := 0) (v := N * dist (g 0) (g 1)) dist_nonneg le_rfl hwin le_rfl
      (by positivity) le_rfl
    rwa [hP N le_rfl, sub_zero, show P 0 = g 0 by simpa using hP 0 (Nat.zero_le N)] at this

/-- **Geodesics exist.** -/
theorem exists_isGeodesic (hX : IsLocallyCN X r) (hr : 0 < r) (hch : HasShortChains X) (x y : X) :
    ∃ (γ : ℝ → X) (L : ℝ), IsGeodesic γ L x y := by
  have hs : 8 * (r / 16) < r := by linarith
  obtain ⟨N, c, hc0, hcN, hc, -⟩ := hch x y (r / 16) (by positivity)
  have hs0 : 0 ≤ r / 16 := by positivity
  obtain ⟨G, hG⟩ := hX.exists_straightens hs hs0 hc
  have hfix := hG.isFixedChain hX hs hs0 hc
  have hfine := hG.isFine hX hs hs0 hc
  have hlen := IsFixedChain.mul_dist_eq hX hs (by positivity) hch hfix hfine
  obtain ⟨P, hP, hwin⟩ := hfix.exists_curve hX hfine (by linarith)
  rw [hG.zero, hc0, hG.last, hcN] at hlen
  refine ⟨P, N * dist (G 0) (G 1), isGeodesic_of_dist_le (by positivity) ?_ ?_
    (fun u v hu huv hv => dist_le_of_windows dist_nonneg le_rfl hwin hu huv hv)
    (by rw [hG.zero, hc0, hlen])⟩
  · rw [← hc0, ← hG.zero]
    simpa using hP 0 (Nat.zero_le N)
  · rw [hP N le_rfl, hG.last, hcN]

/-- The midpoint inequality for a short side and any corner. -/
theorem sq_dist_mid_le_of_short (hX : IsLocallyCN X r) (hs : 8 * s < r) (hs0 : 0 < s)
    (hch : HasShortChains X) (hm : IsMid x y m) (hxy : dist x y ≤ s / 2) :
    dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  obtain ⟨γ, L, hγ⟩ := exists_isGeodesic hX (by linarith) hch z x
  have hL := length_eq_dist hγ
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (L / (s / 2)))
  rw [max_lt_iff] at hN
  have hNR : (0 : ℝ) < N := hN.1
  have hN0 : 0 < N := by exact_mod_cast hN.1
  have hstep : L / N ≤ s / 2 :=
    (div_le_iff₀ hNR).2 (by have := (div_lt_iff₀ (half_pos hs0)).1 hN.2; linarith)
  have hb : 0 ≤ L / N := div_nonneg hγ.1 hNR.le
  have hNb : (N : ℝ) * (L / N) = L := by field_simp
  set g : ℕ → X := fun i => γ (i * (L / N))
  have hmem : ∀ i : ℕ, i ≤ N → (i : ℝ) * (L / N) ∈ Icc 0 L := fun i hi =>
    ⟨by positivity, by
      calc (i : ℝ) * (L / N) ≤ N * (L / N) := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hb
        _ = L := hNb⟩
  have hgd : ∀ i j : ℕ, i ≤ j → j ≤ N → dist (g i) (g j) = (j - i : ℝ) * (L / N) :=
    fun i j hij hj => by
      rw [dist_geodesic hγ (hmem i (hij.trans hj)) (hmem j hj), abs_sub_comm, ← sub_mul,
        abs_of_nonneg (mul_nonneg (sub_nonneg.2 (by exact_mod_cast hij)) hb)]
  have hgfix : IsFixedChain N g := fun i hi => by
    constructor <;>
      rw [hgd _ _ (by omega) (by omega), hgd _ _ (by omega) (by omega)] <;> push_cast <;> ring
  have hgfine : IsFine (s / 2) N g := fun i hi => by
    rw [hgd i (i + 1) (by omega) hi]
    push_cast
    linarith
  have hg0 : g 0 = z := by simp [g, hγ.2.1]
  have hgN : g N = x := by simp only [g]; rw [hNb, hγ.2.2.1]
  -- the chain to `y`
  set c := Function.update g N y
  have hgs : IsFine s N g := fun i hi => (hgfine i hi).trans (by linarith)
  have hcg : ∀ i ≤ N, dist (g i) (c i) ≤ dist x y := fun i hi => by
    rcases hi.eq_or_lt with rfl | hi
    · simp [c, hgN]
    · simp [c, hi.ne]
  have hc : IsFine s N c := fun i hi => by
    rcases Nat.lt_or_ge (i + 1) N with hi' | hi'
    · simpa [c, hi.ne, hi'.ne] using hgs i hi
    · obtain rfl : N = i + 1 := by omega
      simp only [c, Function.update_self, Function.update_of_ne hi.ne]
      linarith [dist_triangle (g i) (g (i + 1)) y, hgfine i hi, hgN ▸ hxy]
  obtain ⟨G, hG⟩ := hX.exists_straightens hs hs0.le hc
  have hclose : ∀ i ≤ N, dist (g i) (G i) ≤ dist x y := fun i hi =>
    (hX.straightens_self hs hs0.le hgs hgfix).dist_le hX hs hs0.le hgs hc hG
      (fun i hi => (hcg i hi).trans (by linarith)) hcg (fun _ _ => by linarith) hi
  have hGfine := hG.isFine hX hs hs0.le hc
  have hGfix := hG.isFixedChain hX hs hs0.le hc
  have hG0 : G 0 = z := by rw [hG.zero]; simp [c, hN0.ne, hg0]
  have hGN : G N = y := by rw [hG.last]; simp [c]
  have hlen := IsFixedChain.mul_dist_eq hX hs hs0 hch hGfix hGfine
  rw [hG0, hGN] at hlen
  -- the middles of the rungs
  have hex : ∀ i, ∃ n, (i ≤ N → IsMid (g i) (G i) n) := fun i => by
    by_cases hi : i ≤ N
    · obtain ⟨n, hn⟩ := hX.exists_mid ((hclose i hi).trans_lt (by linarith))
      exact ⟨n, fun _ => hn⟩
    · exact ⟨z, fun h => absurd h hi⟩
  choose n hn using hex
  have hn0 : n 0 = z := by
    refine hX.mid_unique (hn 0 (Nat.zero_le N)) (m' := z) ?_ ?_
    · rw [hg0, hG0]; simp [IsMid]
    · rw [hg0, hG0]; simpa using (by linarith : (0 : ℝ) < r)
  have hnN : n N = m :=
    hX.mid_unique (hn N le_rfl) (by rw [hgN, hGN]; exact hm)
      (by rw [hgN, hGN]; linarith)
  set δ := fun i => dist (g i) (G i)
  have hstepG : ∀ i < N, dist (G i) (G (i + 1)) = dist z y / N := fun i hi => by
    rw [hGfix.dist_eq hi, eq_div_iff hNR.ne', ← hlen, hG0, mul_comm]
  have hquad : ∀ i < N, dist (n i) (n (i + 1)) ^ 2 ≤
      ((L / N) ^ 2 + (dist z y / N) ^ 2) / 2 - (δ i - δ (i + 1)) ^ 2 / 4 := by
    intro i hi
    have hgi := hgfine i hi
    have hGi := hGfine i hi
    have h1 := hclose i hi.le
    have h2 := hclose (i + 1) hi
    have hd := hX.sq_dist_mid_mid_le (D := 2 * s) (by linarith) (hn i hi.le) (hn (i + 1) hi)
      (by linarith) (by linarith) (by linarith)
      (by linarith [dist_triangle (g i) (g (i + 1)) (G (i + 1))])
      (by linarith [dist_triangle (G i) (g i) (g (i + 1)), dist_comm (G i) (g i)])
      (by linarith)
    rwa [hgd i (i + 1) (by omega) hi, hstepG i hi, Nat.cast_succ, add_sub_cancel_left,
      one_mul] at hd
  have hpath : dist z m ^ 2 ≤ N * ∑ i ∈ Finset.range N, dist (n i) (n (i + 1)) ^ 2 := by
    have h := dist_le_range_sum_dist n N
    rw [hn0, hnN] at h
    refine (pow_le_pow_left₀ dist_nonneg h 2).trans ?_
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.range N)
      (f := fun i => dist (n i) (n (i + 1)))
  have hvar : dist x y ^ 2 ≤ N * ∑ i ∈ Finset.range N, (δ i - δ (i + 1)) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.range N) (f := fun i => δ i - δ (i + 1))
    rw [Finset.sum_range_sub' δ] at h
    simp only [δ, hg0, hG0, dist_self, hgN, hGN, zero_sub, neg_sq, Finset.card_range] at h
    exact h
  have hsum : ∑ i ∈ Finset.range N, dist (n i) (n (i + 1)) ^ 2 ≤
      N * (((L / N) ^ 2 + (dist z y / N) ^ 2) / 2) -
        (∑ i ∈ Finset.range N, (δ i - δ (i + 1)) ^ 2) / 4 := by
    refine (Finset.sum_le_sum fun i hi => hquad i (Finset.mem_range.1 hi)).trans_eq ?_
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_div]
  have hm2 := mul_le_mul_of_nonneg_left hsum hNR.le
  rw [mul_sub, ← mul_assoc, show (N : ℝ) * N * (((L / N) ^ 2 + (dist z y / N) ^ 2) / 2) =
    (L ^ 2 + dist z y ^ 2) / 2 by field_simp, hL] at hm2
  linarith

/-- **The theorem of Cartan and Hadamard.** The midpoint inequality holds everywhere. -/
theorem isMidpointCN (hX : IsLocallyCN X r) (hr : 0 < r) (hch : HasShortChains X) :
    IsMidpointCN X := by
  have hs : 8 * (r / 16) < r := by linarith
  suffices key : ∀ (k : ℕ) (z x y : X) (γ : ℝ → X) (L : ℝ), IsGeodesic γ L x y →
      L ≤ 2 ^ k * (r / 32) →
        dist z (γ (L / 2)) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - L ^ 2 / 4 by
    intro z x y γ L hγ
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (L / (r / 32)) (one_lt_two : (1 : ℝ) < 2)
    simp only [← dist_edist]
    exact key k z x y γ L hγ ((div_le_iff₀ (by positivity)).1 hk.le)
  intro k
  induction k with
  | zero =>
    intro z x y γ L hγ hL
    have hmem : L / 2 ∈ Icc 0 L := ⟨by linarith [hγ.1], by linarith [hγ.1]⟩
    have hd := length_eq_dist hγ
    have hm := isMid_geodesic_half hγ
    have := sq_dist_mid_le_of_short hX hs (by positivity) hch hm (z := z)
      (by rw [← hd]; simp at hL; linarith)
    rwa [← hd] at this
  | succ k ih =>
    intro z x y γ L hγ hL
    have hL0 := hγ.1
    rw [pow_succ] at hL
    have half : ∀ u, 0 ≤ u → u + L / 2 ≤ L →
        dist z (γ (u + L / 4)) ^ 2 ≤
          (dist z (γ u) ^ 2 + dist z (γ (u + L / 2)) ^ 2) / 2 - L ^ 2 / 16 := fun u hu hu' => by
      have := ih z _ _ _ _ (isGeodesic_shift hγ hu (by linarith : u ≤ u + L / 2) hu') (by linarith)
      rw [add_sub_cancel_left] at this
      rw [show u + L / 4 = u + L / 2 / 2 by ring]
      linarith
    have h1 := half 0 le_rfl (by linarith)
    have h2 := half (L / 4) (by linarith) (by linarith)
    have h3 := half (L / 2) (by linarith) (by linarith)
    rw [zero_add, zero_add, hγ.2.1] at h1
    rw [show L / 4 + L / 4 = L / 2 by ring, show L / 4 + L / 2 = 3 * L / 4 by ring] at h2
    rw [show L / 2 + L / 4 = 3 * L / 4 by ring, show L / 2 + L / 2 = L by ring, hγ.2.2.1] at h3
    linarith

/-- A complete simply connected length space that is locally CAT(0), uniformly, is CAT(0). -/
theorem isCATZero_of_locallyCN (hX : IsLocallyCN X r) (hr : 0 < r) (hch : HasShortChains X) :
    EMetric.IsCATZero X :=
  (isMidpointCN hX hr hch).isCATZero (fun _ _ h => edist_eq_zero.1 h) (exists_isGeodesic hX hr hch)

end GarsideBaxter.CATZero
